package org.probmat.rete;

import java.math.BigDecimal;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.reasoner.rulesys.BuiltinRegistry;
import org.apache.jena.reasoner.rulesys.RuleContext;
import org.apache.jena.reasoner.rulesys.builtins.BaseBuiltin;

/** Deterministic value keys for data-property joins; source triples remain separate events. */
public final class OwlRlBuiltins {
    private OwlRlBuiltins() {}
    public static final String KEY_NAMESPACE = "urn:probmat:internal:key:";
    private static final BaseBuiltin VALUE_KEY = new BaseBuiltin() {
        @Override public String getName() { return "probmatValueKey"; }
        @Override public int getArgLength() { return 2; }
        @Override public boolean bodyCall(Node[] args, int length, RuleContext context) {
            checkArgs(length, context);
            Node value = getArg(0, args, context);
            if (value.isLiteral() && !value.getLiteral().isWellFormed()) return false;
            Node key = key(value);
            return context.getEnv().bind(args[1], key);
        }
    };

    public static void register() {
        BuiltinRegistry.theRegistry.register(VALUE_KEY);
        BuiltinRegistry.theRegistry.register(new BaseBuiltin() {
            @Override public String getName() { return "probmatLiteral"; }
            @Override public int getArgLength() { return 2; }
            @Override public boolean bodyCall(Node[] args, int length, RuleContext context) {
                checkArgs(length, context);
                String encoded = getArg(0, args, context).getLiteralLexicalForm();
                String term = new String(java.util.Base64.getUrlDecoder().decode(encoded), java.nio.charset.StandardCharsets.UTF_8);
                Node literal = org.apache.jena.sparql.util.NodeFactoryExtra.parseNode(term);
                Node bound = getArg(1, args, context);
                if (bound.isVariable()) return context.getEnv().bind(args[1], literal);
                return bound.isLiteral() && bound.getLiteral().isWellFormed() && key(bound).equals(key(literal));
            }
        });
        BuiltinRegistry.theRegistry.register(new BaseBuiltin() {
            @Override public String getName() { return "probmatIri"; }
            @Override public int getArgLength() { return 2; }
            @Override public boolean bodyCall(Node[] args, int length, RuleContext context) {
                checkArgs(length, context);
                Node iri = org.apache.jena.graph.NodeFactory.createURI(new String(java.util.Base64.getUrlDecoder().decode(
                        getArg(0, args, context).getLiteralLexicalForm()), java.nio.charset.StandardCharsets.UTF_8));
                Node bound = getArg(1, args, context);
                if (bound.isVariable()) return context.getEnv().bind(args[1], iri);
                return bound.equals(iri);
            }
        });
        for (boolean negate : new boolean[] {false, true}) BuiltinRegistry.theRegistry.register(new BaseBuiltin() {
            @Override public String getName() { return negate ? "probmatOutsideRange" : "probmatInRange"; }
            @Override public int getArgLength() { return 2; }
            @Override public boolean bodyCall(Node[] args, int length, RuleContext context) {
                checkArgs(length, context);
                Node value = getArg(0, args, context), type = getArg(1, args, context);
                if (!value.isLiteral()) return false;
                // The value of a literal of an unknown datatype is unknown: it is provably neither inside nor outside a range.
                if (unknownDatatype(value) && !type.getURI().equals("http://www.w3.org/2000/01/rdf-schema#Literal")) return false;
                boolean matches = inRange(value, type.getURI());
                return negate != matches;
            }
        });
        BuiltinRegistry.theRegistry.register(new BaseBuiltin() {
            @Override public String getName() { return "probmatDifferentValues"; }
            @Override public int getArgLength() { return 2; }
            @Override public boolean bodyCall(Node[] args, int length, RuleContext context) {
                checkArgs(length, context);
                Node a = getArg(0, args, context), b = getArg(1, args, context);
                return a.isLiteral() && b.isLiteral() && a.getLiteral().isWellFormed() && b.getLiteral().isWellFormed()
                        && !unknownDatatype(a) && !unknownDatatype(b) && !key(a).equals(key(b));
            }
        });
    }

    /** A datatype that Jena has no definition of; it only keeps the lexical form of such a literal. */
    public static boolean unknownDatatype(org.apache.jena.datatypes.RDFDatatype type) {
        return type != null && type.getClass() == org.apache.jena.datatypes.BaseDatatype.class;
    }

    private static boolean unknownDatatype(Node literal) {
        return unknownDatatype(literal.getLiteralDatatype());
    }

    public static boolean inRange(Node node, String iri) {
        if (!node.isLiteral() || !node.getLiteral().isWellFormed()) return false;
        if (iri.equals("http://www.w3.org/2000/01/rdf-schema#Literal")) return true;
        var type = org.apache.jena.datatypes.TypeMapper.getInstance().getTypeByName(iri);
        if (type == null) throw new IllegalArgumentException("Unsupported datatype: " + iri);
        Object value = node.getLiteralValue();
        String xsd = "http://www.w3.org/2001/XMLSchema#";
        // Decimal-derived integer membership depends on the value, not its spelling.
        if (value instanceof Number && node.getLiteralDatatype() instanceof org.apache.jena.datatypes.xsd.XSDDatatype source
                && source.isBaseTypeCompatible(NodeFactory.createLiteralDT("0", org.apache.jena.datatypes.xsd.XSDDatatype.XSDdecimal).getLiteral())
                && type instanceof org.apache.jena.datatypes.xsd.XSDDatatype target
                && target.isBaseTypeCompatible(NodeFactory.createLiteralDT("0", org.apache.jena.datatypes.xsd.XSDDatatype.XSDdecimal).getLiteral())) {
            String canonical = new BigDecimal(value.toString()).stripTrailingZeros().toPlainString();
            return type.isValid(canonical);
        }
        if (iri.equals(xsd + "dateTimeStamp")) {
            return inRange(node, xsd + "dateTime") && node.getLiteralLexicalForm().matches(".*(?:Z|[+-]\\d\\d:\\d\\d)$");
        }
        if (value instanceof String text && node.getLiteralDatatype() instanceof org.apache.jena.datatypes.xsd.XSDDatatype source
                && type instanceof org.apache.jena.datatypes.xsd.XSDDatatype target
                && source.isBaseTypeCompatible(NodeFactory.createLiteralString("").getLiteral())
                && target.isBaseTypeCompatible(NodeFactory.createLiteralString("").getLiteral())) {
            return type.isValid(text) && type.parse(text).equals(text);
        }
        return type.isValidLiteral(node.getLiteral());
    }

    private static Node key(Node node) {
        if (!node.isLiteral()) return node;
        if (!node.getLiteral().isWellFormed()) throw new IllegalArgumentException("Ill-typed key literal: " + node);
        Object value = node.getLiteralValue();
        String type = node.getLiteralDatatypeURI();
        String text;
        if (value instanceof Float number) {
            text = "float:" + Integer.toHexString(Float.floatToIntBits(number));
        } else if (value instanceof Double number) {
            text = "double:" + Long.toHexString(Double.doubleToLongBits(number));
        } else if (value instanceof Number number) {
            try { text = "number:" + new BigDecimal(number.toString()).stripTrailingZeros().toPlainString(); }
            catch (NumberFormatException ex) { text = "number:" + number; }
        } else if (value instanceof Boolean) {
            text = "boolean:" + value;
        } else if (!node.getLiteralLanguage().isEmpty()) {
            text = "lang:" + node.getLiteralLanguage().toLowerCase(java.util.Locale.ROOT) + ":" + node.getLiteralLexicalForm();
        } else if (value instanceof String) {
            String family = node.getLiteralDatatype() instanceof org.apache.jena.datatypes.xsd.XSDDatatype dt
                    && dt.isBaseTypeCompatible(NodeFactory.createLiteralString("").getLiteral())
                    ? org.apache.jena.datatypes.xsd.XSDDatatype.XSDstring.getURI() : type;
            text = family + ":" + value;
        } else if (value instanceof org.apache.jena.datatypes.xsd.XSDDateTime time) {
            String family = type.endsWith("#dateTimeStamp") ? type.substring(0, type.length() - 5) : type;
            text = family + ":" + time.toString();
        } else if (value instanceof byte[] bytes) {
            text = type + ":" + java.util.HexFormat.of().formatHex(bytes);
        } else if (unknownDatatype(node)) {
            // Only the same lexical form is known to be the same value.
            text = "term:" + type + ":" + node.getLiteralLexicalForm();
        } else {
            throw new IllegalArgumentException("Unsupported key value datatype: " + type);
        }
        return NodeFactory.createLiteralString(text);
    }
}
