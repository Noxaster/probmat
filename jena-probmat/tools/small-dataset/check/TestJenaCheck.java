import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Comparator;
import java.util.List;
import java.util.concurrent.TimeUnit;

public final class TestJenaCheck {
    static void check(Path root, String name, String annotation, String reference, boolean valid) throws Exception {
        Path data = root.resolve(name);
        Path family = data.resolve("sample");
        Path instance = family.resolve("one");
        Files.createDirectories(instance);
        Files.writeString(data.resolve("manifest.json"), "[{\"family\":\"sample\",\"path\":\"sample/one\"}]");
        Files.writeString(family.resolve("rules.jena"), "");
        String triple = "<http://ex.org/o#a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/o#A>";
        Files.writeString(instance.resolve("abox.ttl"), triple + " .\n<< " + triple
                + " >> <http://ex.org/probmat#prob> \"" + annotation
                + "\"^^<http://www.w3.org/2001/XMLSchema#double> .\n");
        Files.writeString(instance.resolve("materialization.nt"), triple + " .\n");
        Files.writeString(instance.resolve("truth.json"), "{\"abox\":[{\"fact\":[\"A\",\"a\"],\"prob\":\""
                + reference + "\"}]}");
        Path log = data.resolve("check.log");
        Process process = new ProcessBuilder(Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "-cp", System.getProperty("java.class.path"), "JenaCheck", data.toString())
                .redirectErrorStream(true).redirectOutput(log.toFile()).start();
        try {
            if (!process.waitFor(15, TimeUnit.SECONDS)) throw new AssertionError(name + ": check timed out");
            if ((process.exitValue() == 0) != valid) throw new AssertionError(name + ": " + Files.readString(log));
            System.out.println(name + ": " + (valid ? "accepted" : "rejected"));
        } finally {
            process.destroyForcibly();
        }
    }

    public static void main(String[] args) throws Exception {
        Path root = Files.createTempDirectory("probmat-jena-check-");
        try {
            check(root, "valid", "0.5", "1/2", true);
            check(root, "certain", "1.0", "1", true);
            int i = 0;
            for (String value : List.of("NaN", "Infinity", "-Infinity", "0", "-0.5", "1.5")) {
                check(root, "annotation-" + i++, value, "1/2", false);
            }
            i = 0;
            for (String value : List.of("NaN", "Infinity", "0", "-1/2", "3/2")) {
                check(root, "reference-" + i++, "0.5", value, false);
            }
        } finally {
            try (var paths = Files.walk(root)) {
                for (Path path : paths.sorted(Comparator.reverseOrder()).toList()) Files.delete(path);
            }
        }
    }
}
