module
public import PosetBalance.SpecGate
public import PosetBalance.YoungDiagrams
public import PosetBalance.NumericCert
public import PosetBalance.FKG
public import PosetBalance.Propagation
public import PosetBalance.ClassicalFacts

@[expose] public section

namespace PosetBalance

/-- Unconditional 70-diagram Young diagram certificate in the 4×4 square (`verify.py`). -/
theorem final_diagrams70 : Diagrams70Stmt := diagrams70_verified

/-- Unconditional exponential bounds `exp(1) < 11/4` and `exp(2) < 9`. -/
theorem final_expBounds : ExpBoundsStmt := expBounds_verified

/-- Unconditional finite + continuous real-domain certificate for `a = 1429/5000`. -/
theorem final_numericCert_1429 : NumericCertStmt (1429 / 5000) := numericCert_1429

/-- Unconditional finite + continuous real-domain certificate for `a = 28581/100000`. -/
theorem final_numericCert_28581 : NumericCertStmt (28581 / 100000) := numericCert_28581

/-- Unconditional finite distributive lattice FKG inequality on `Finset`. -/
theorem final_finset_fkg : FinsetFKGStmt := finset_fkg

/-- Unconditional proof of all four classical order-polytope facts in `ClassicalOrderPolytopeFacts`. -/
theorem final_classical_order_polytope_facts : ClassicalOrderPolytopeFacts :=
  classicalOrderPolytopeFacts_proved

/-- Main Theorem (`a = 28581/100000 > 2/7`) under the explicit `ClassicalOrderPolytopeFacts` bundle. -/
theorem final_main_theorem_28581 : MainTheorem28581Stmt := main_theorem_28581

/-- Main Theorem (`a = 1429/5000 > 2/7`) under the explicit `ClassicalOrderPolytopeFacts` bundle. -/
theorem final_main_theorem_1429 : MainTheorem1429Stmt := main_theorem_1429

/-- Main Theorem (`δ(P) > 2/7`) under the explicit `ClassicalOrderPolytopeFacts` bundle. -/
theorem final_main_theorem_two_sevenths : MainTheoremTwoSeventhsStmt := main_theorem_two_sevenths

/-- Unconditional zero-hypothesis Main Theorem (`δ(P) > 28581/100000 > 2/7`). -/
theorem final_unconditional_28581 : BalanceBoundStmt (28581 / 100000) :=
  final_main_theorem_28581 final_classical_order_polytope_facts

/-- Unconditional zero-hypothesis Main Theorem (`δ(P) > 1429/5000 > 2/7`). -/
theorem final_unconditional_1429 : BalanceBoundStmt (1429 / 5000) :=
  final_main_theorem_1429 final_classical_order_polytope_facts

/-- Unconditional zero-hypothesis Main Theorem (`δ(P) > 2/7`). -/
theorem final_unconditional_two_sevenths : BalanceBoundStmt (2 / 7) :=
  final_main_theorem_two_sevenths final_classical_order_polytope_facts

end PosetBalance
