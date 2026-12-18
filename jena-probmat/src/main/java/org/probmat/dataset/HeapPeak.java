package org.probmat.dataset;

import java.lang.management.GarbageCollectorMXBean;
import java.lang.management.ManagementFactory;
import java.lang.management.MemoryPoolMXBean;
import java.lang.management.MemoryType;
import java.lang.management.MemoryUsage;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

import javax.management.NotificationEmitter;
import javax.management.openmbean.CompositeData;

import com.sun.management.GarbageCollectionNotificationInfo;

/**
 * The largest live heap after any garbage collection of this JVM, from the collectors' notifications. The resident
 * set size of the process is recorded outside the JVM (/usr/bin/time -v); this is the heap part of it, net of garbage.
 */
public final class HeapPeak {
    private static volatile long peakAfterGc;
    private static boolean installed;

    private HeapPeak() {}

    /** Starts listening to every collector; a second call does nothing. */
    public static synchronized void install() {
        if (installed) return;
        installed = true;
        Set<String> heapPools = new HashSet<>();
        for (MemoryPoolMXBean mp : ManagementFactory.getMemoryPoolMXBeans()) {
            if (mp.getType() == MemoryType.HEAP) heapPools.add(mp.getName());
        }
        for (GarbageCollectorMXBean gc : ManagementFactory.getGarbageCollectorMXBeans()) {
            ((NotificationEmitter) gc).addNotificationListener((n, hb) -> {
                if (!n.getType().equals(GarbageCollectionNotificationInfo.GARBAGE_COLLECTION_NOTIFICATION)) return;
                GarbageCollectionNotificationInfo info = GarbageCollectionNotificationInfo.from((CompositeData) n.getUserData());
                long used = 0;
                for (Map.Entry<String, MemoryUsage> e : info.getGcInfo().getMemoryUsageAfterGc().entrySet()) {
                    if (heapPools.contains(e.getKey())) used += e.getValue().getUsed();
                }
                if (used > peakAfterGc) peakAfterGc = used;
            }, null, null);
        }
    }

    /** The peak live heap after a collection in bytes; 0 before the first collection. */
    public static long peakAfterGcBytes() {
        return peakAfterGc;
    }
}
