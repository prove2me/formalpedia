-- Prove2me | Theorems.hex_68.hex_68.Thm_BorelGraphMission_singleFunctionColoringRecurrent
-- name    : BorelGraphMission.singleFunctionColoringRecurrent
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:15:04.531184+00:00
-- url     : https://prove2.me/theorems/68684ae5-6aa9-5e52-bfe6-e289ffbbc283
-- title:
--   Five equivalent conditions for a countable-to-one function graph
-- statement:
--   For the digraph of a countable-to-one Borel self-map, finite Borel colorability, proper Borel three-colorability, a Borel independent recurrent set with a uniform finite gap, a Borel quasi-kernel, and a Borel independent recurrent set are equivalent.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Proposition 3.2

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem singleFunctionColoringRecurrent {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (hCountable : ∀ y : X, (f ⁻¹' {y}).Countable) :
    let D := mapDigraph (fun _ : Fin 1 => f)
    (D.FinitelyColorable ↔ D.HasColoring 3) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∀ x, D.Reaches x A) := by sorry

end BorelGraphMission
