module
public import PosetBalance.SpecGate
public import PosetBalance.FinalTheorem

@[expose] public section

namespace PosetBalance.Audit

/-- Definitional `rfl` lock for the 70 Young diagrams certificate. -/
theorem lock_diagrams70 :
    (PosetBalance.final_diagrams70 : PosetBalance.Diagrams70Stmt) =
      PosetBalance.final_diagrams70 := rfl

/-- Definitional `rfl` lock for the exponential bounds `exp(1) < 11/4 ∧ exp(2) < 9`. -/
theorem lock_expBounds :
    (PosetBalance.final_expBounds : PosetBalance.ExpBoundsStmt) =
      PosetBalance.final_expBounds := rfl

/-- Definitional `rfl` lock for the full finite + continuous certificate at `1429/5000`. -/
theorem lock_numericCert_1429 :
    (PosetBalance.final_numericCert_1429 : PosetBalance.NumericCertStmt (1429 / 5000)) =
      PosetBalance.final_numericCert_1429 := rfl

/-- Definitional `rfl` lock for the full finite + continuous certificate at `28581/100000`. -/
theorem lock_numericCert_28581 :
    (PosetBalance.final_numericCert_28581 : PosetBalance.NumericCertStmt (28581 / 100000)) =
      PosetBalance.final_numericCert_28581 := rfl

/-- Definitional `rfl` lock for the unconditional finite distributive lattice FKG inequality. -/
theorem lock_finset_fkg :
    (PosetBalance.final_finset_fkg : PosetBalance.FinsetFKGStmt) =
      PosetBalance.final_finset_fkg := rfl

/-- Definitional `rfl` lock for the discharged classical order-polytope facts bundle. -/
theorem lock_classical_order_polytope_facts :
    (PosetBalance.final_classical_order_polytope_facts : PosetBalance.ClassicalOrderPolytopeFacts) =
      PosetBalance.final_classical_order_polytope_facts := rfl

/-- Definitional `rfl` lock for the Main Theorem at `28581/100000`. -/
theorem lock_main_theorem_28581 :
    (PosetBalance.final_main_theorem_28581 : PosetBalance.MainTheorem28581Stmt) =
      PosetBalance.final_main_theorem_28581 := rfl

/-- Definitional `rfl` lock for the Main Theorem at `1429/5000`. -/
theorem lock_main_theorem_1429 :
    (PosetBalance.final_main_theorem_1429 : PosetBalance.MainTheorem1429Stmt) =
      PosetBalance.final_main_theorem_1429 := rfl

/-- Definitional `rfl` lock for the strict `2/7` balance bound. -/
theorem lock_main_theorem_two_sevenths :
    (PosetBalance.final_main_theorem_two_sevenths : PosetBalance.MainTheoremTwoSeventhsStmt) =
      PosetBalance.final_main_theorem_two_sevenths := rfl

/-- Definitional `rfl` lock for the unconditional zero-hypothesis Main Theorem at `28581/100000`. -/
theorem lock_unconditional_28581 :
    (PosetBalance.final_unconditional_28581 : PosetBalance.BalanceBoundStmt (28581 / 100000)) =
      PosetBalance.final_unconditional_28581 := rfl

/-- Definitional `rfl` lock for the unconditional zero-hypothesis Main Theorem at `1429/5000`. -/
theorem lock_unconditional_1429 :
    (PosetBalance.final_unconditional_1429 : PosetBalance.BalanceBoundStmt (1429 / 5000)) =
      PosetBalance.final_unconditional_1429 := rfl

/-- Definitional `rfl` lock for the unconditional zero-hypothesis strict `2/7` balance bound. -/
theorem lock_unconditional_two_sevenths :
    (PosetBalance.final_unconditional_two_sevenths : PosetBalance.BalanceBoundStmt (2 / 7)) =
      PosetBalance.final_unconditional_two_sevenths := rfl

/-- Unfolded `rfl` definitional type-identity locks against `SpecGate.lean`. -/
theorem lock_main_28581_unfolded :
    PosetBalance.MainTheorem28581Stmt =
      (PosetBalance.ClassicalOrderPolytopeFacts →
        ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
          PosetBalance.IsNotTotalOrder P →
            ∃ x y : P, ((28581 / 100000 : ℚ) : ℝ) <
              min (PosetBalance.probLt P x y) (PosetBalance.probLt P y x)) := rfl

theorem lock_main_two_sevenths_unfolded :
    PosetBalance.MainTheoremTwoSeventhsStmt =
      (PosetBalance.ClassicalOrderPolytopeFacts →
        ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
          PosetBalance.IsNotTotalOrder P →
            ∃ x y : P, ((2 / 7 : ℚ) : ℝ) <
              min (PosetBalance.probLt P x y) (PosetBalance.probLt P y x)) := rfl

/-- Unfolded `rfl` definitional type-identity locks for the zero-hypothesis unconditional statements. -/
theorem lock_unconditional_28581_unfolded :
    PosetBalance.BalanceBoundStmt (28581 / 100000) =
      (∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
        PosetBalance.IsNotTotalOrder P →
          ∃ x y : P, ((28581 / 100000 : ℚ) : ℝ) <
            min (PosetBalance.probLt P x y) (PosetBalance.probLt P y x)) := rfl

theorem lock_unconditional_two_sevenths_unfolded :
    PosetBalance.BalanceBoundStmt (2 / 7) =
      (∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
        PosetBalance.IsNotTotalOrder P →
          ∃ x y : P, ((2 / 7 : ℚ) : ℝ) <
            min (PosetBalance.probLt P x y) (PosetBalance.probLt P y x)) := rfl

/-- Single top-level audited bundle aggregating all certificates and conditional main theorems. -/
theorem verified_bundle :
    PosetBalance.Diagrams70Stmt ∧
    PosetBalance.ExpBoundsStmt ∧
    PosetBalance.NumericCertStmt (1429 / 5000) ∧
    PosetBalance.NumericCertStmt (28581 / 100000) ∧
    PosetBalance.FinsetFKGStmt ∧
    PosetBalance.MainTheorem28581Stmt ∧
    PosetBalance.MainTheorem1429Stmt ∧
    PosetBalance.MainTheoremTwoSeventhsStmt :=
  ⟨PosetBalance.final_diagrams70,
   PosetBalance.final_expBounds,
   PosetBalance.final_numericCert_1429,
   PosetBalance.final_numericCert_28581,
   PosetBalance.final_finset_fkg,
   PosetBalance.final_main_theorem_28581,
   PosetBalance.final_main_theorem_1429,
   PosetBalance.final_main_theorem_two_sevenths⟩

/-- Complete zero-hypothesis audited bundle aggregating all certificates, discharged
classical order-polytope facts, and unconditional balance theorems. -/
theorem verified_unconditional_bundle :
    PosetBalance.Diagrams70Stmt ∧
    PosetBalance.ExpBoundsStmt ∧
    PosetBalance.NumericCertStmt (1429 / 5000) ∧
    PosetBalance.NumericCertStmt (28581 / 100000) ∧
    PosetBalance.FinsetFKGStmt ∧
    PosetBalance.ClassicalOrderPolytopeFacts ∧
    PosetBalance.BalanceBoundStmt (28581 / 100000) ∧
    PosetBalance.BalanceBoundStmt (1429 / 5000) ∧
    PosetBalance.BalanceBoundStmt (2 / 7) :=
  ⟨PosetBalance.final_diagrams70,
   PosetBalance.final_expBounds,
   PosetBalance.final_numericCert_1429,
   PosetBalance.final_numericCert_28581,
   PosetBalance.final_finset_fkg,
   PosetBalance.final_classical_order_polytope_facts,
   PosetBalance.final_unconditional_28581,
   PosetBalance.final_unconditional_1429,
   PosetBalance.final_unconditional_two_sevenths⟩

end PosetBalance.Audit
