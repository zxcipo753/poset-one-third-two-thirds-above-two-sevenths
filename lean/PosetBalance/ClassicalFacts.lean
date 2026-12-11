module
public import PosetBalance.SpecGate
public import PosetBalance.IdealEndpoints
public import PosetBalance.IdealLastMono
public import PosetBalance.KahnSaksLogConcave
public import PosetBalance.OrderPolytopeGap

@[expose] public section

namespace PosetBalance

/-- Complete Mathlib Lean 4 proof of all four classical order-polytope facts
(`ideal_endpoints`, `ideal_last_mono`, `kahn_saks_log_concave`, `order_polytope_gap_bound`). -/
theorem classicalOrderPolytopeFacts_proved : ClassicalOrderPolytopeFacts :=
  ⟨ideal_endpoints_proved,
   ideal_last_mono_proved,
   kahn_saks_log_concave_proved,
   order_polytope_gap_bound_proved⟩

end PosetBalance
