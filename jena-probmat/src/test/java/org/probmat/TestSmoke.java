package org.probmat;

import static org.junit.jupiter.api.Assertions.assertTrue;

import org.apache.jena.reasoner.InfGraph;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.junit.jupiter.api.Test;

public class TestSmoke {
    @Test
    public void runningExampleMaterializesInForwardReteMode() {
        GenericRuleReasoner reasoner = new GenericRuleReasoner(RunningExample.rules());
        reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
        InfGraph inf = reasoner.bind(RunningExample.abox());
        assertTrue(inf.contains(RunningExample.worksInDublin));
        assertTrue(inf.contains(RunningExample.worksInIreland));
        assertTrue(inf.contains(RunningExample.employedAlice));
        assertTrue(inf.contains(RunningExample.bottom));
    }
}
