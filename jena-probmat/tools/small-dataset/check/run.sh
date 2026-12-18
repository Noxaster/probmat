#!/bin/sh
set -e
cd "$(dirname "$0")"
mvn -q dependency:build-classpath -Dmdep.outputFile=target/cp.txt
mkdir -p target/classes
javac -cp "$(cat target/cp.txt)" -d target/classes JenaCheck.java TestJenaCheck.java
java -cp "target/classes:$(cat target/cp.txt)" TestJenaCheck
java -cp "target/classes:$(cat target/cp.txt)" JenaCheck ../data
