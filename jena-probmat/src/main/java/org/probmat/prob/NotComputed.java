package org.probmat.prob;

/**
 * Thrown when an exact computation exceeds its budget: a lineage with too many terms, a Shannon expansion with too
 * many steps, or a closure core that is too large to enumerate. The fact is then reported as not computed, with the
 * reason.
 */
public final class NotComputed extends RuntimeException {
    private final int recordingLimit;

    public NotComputed(String reason) {
        this(reason, 0);
    }

    private NotComputed(String reason, int recordingLimit) {
        super(reason, null, false, false);
        this.recordingLimit = recordingLimit;
    }

    /** A deterministic limit on the complete record, distinct from a target's work or deadline. */
    public static NotComputed recordedProofLimit(int limit) {
        if (limit <= 0) throw new IllegalArgumentException("recordMaxProofs must be positive");
        return new NotComputed("Recorded OWL proof limit exceeds " + limit, limit);
    }

    public boolean isRecordedProofLimit(int limit) {
        return recordingLimit > 0 && recordingLimit == limit;
    }
}
