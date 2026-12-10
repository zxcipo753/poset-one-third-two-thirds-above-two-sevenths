module
public import PosetBalance.SpecGate
public import PosetBalance.YoungDiagrams
public import PosetBalance.NumericCert
public import PosetBalance.FKG
public import PosetBalance.Propagation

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

/-- Main Theorem (`a = 28581/100000 > 2/7`) under the explicit `ClassicalOrderPolytopeFacts` bundle. -/
theorem final_main_theorem_28581 : MainTheorem28581Stmt := main_theorem_28581

/-- Main Theorem (`a = 1429/5000 > 2/7`) under the explicit `ClassicalOrderPolytopeFacts` bundle. -/
theorem final_main_theorem_1429 : MainTheorem1429Stmt := main_theorem_1429

/-- Main Theorem (`δ(P) > 2/7`) under the explicit `ClassicalOrderPolytopeFacts` bundle. -/
theorem final_main_theorem_two_sevenths : MainTheoremTwoSeventhsStmt := main_theorem_two_sevenths

end PosetBalance
