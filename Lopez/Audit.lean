import Lopez

/-!
# Statement and trust audit

This file contains no proofs. It displays the exact definitions and checks
the transitive axiom dependencies of each conclusion.
-/

#print Lopez.Admissible
#print Lopez.independence
#print Lopez.M
#print Lopez.oddPart
#print Lopez.F
#print Lopez.Conjecture61
#check Lopez.not_conjecture61
#check Lopez.counterexample
#check Lopez.direct_counterexample
#check Lopez.linear_gap
#check Lopez.interval_gap
#check Lopez.all_large_thresholds
#check Lopez.all_large_lengths

/-- info: 'Lopez.not_conjecture61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.not_conjecture61

/-- info: 'Lopez.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.counterexample

/-- info: 'Lopez.direct_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.direct_counterexample

/-- info: 'Lopez.linear_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.linear_gap

/-- info: 'Lopez.interval_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.interval_gap

/-- info: 'Lopez.all_large_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.all_large_thresholds

/-- info: 'Lopez.all_large_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez.all_large_lengths

#print axioms Lopez.not_conjecture61
#print axioms Lopez.counterexample
#print axioms Lopez.direct_counterexample
#print axioms Lopez.linear_gap
#print axioms Lopez.interval_gap
#print axioms Lopez.all_large_thresholds
#print axioms Lopez.all_large_lengths
