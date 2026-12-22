#!/bin/sh
# Stands in for z3 in the tests: answers `unsat` only when given exactly
# `-in -T:7`, and otherwise prints its arguments, which is not an answer.
if [ "$*" = "-in -T:7" ]; then echo unsat; else echo "$*"; fi
