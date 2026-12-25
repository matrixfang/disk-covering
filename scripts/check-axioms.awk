# First input is the audit source. Second input is Lean's fresh output.
NR == FNR {
    if ($1 == "#print" && $2 == "axioms") {
        name = "\047" $3 "\047"
        if (name in expected) {
            print "Duplicate audit entry:", name
            bad = 1
        }
        expected[name] = 1
    }
    next
}
/ depends on axioms: / {
    if (!($1 in expected) || $0 != $1 " depends on axioms: [propext, Classical.choice, Quot.sound]") {
        print "Unexpected report:", $0
        bad = 1
    }
    delete expected[$1]
    count++
    if ($1 == "\047" main "\047") {
        print
        found = 1
    }
}
END {
    for (name in expected) {
        print "Missing report:", name
        bad = 1
    }
    if (!found) print "Missing public theorem:", main
    if (count != total) print "Expected", total, "reports, received", count + 0
    if (bad || !found || count != total) exit 1
    print count, "axiom reports verified"
}
