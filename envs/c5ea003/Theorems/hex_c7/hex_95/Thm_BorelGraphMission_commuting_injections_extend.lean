-- Prove2me | Theorems.hex_c7.hex_95.Thm_BorelGraphMission_commuting_injections_extend
-- name    : BorelGraphMission.commuting_injections_extend
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:17:19.567192+00:00
-- url     : https://prove2.me/theorems/c7957821-44db-5568-9743-2a0fe9d049f1
-- title:
--   Embed commuting injections into a free Borel integer action
-- statement:
--   The forward-free part of commuting Borel injections admits a Borel injection into a standard Borel space carrying a free Borel $\mathbb Z^n$ action that intertwines each input map with its positive basis generator.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Lemma 6.4

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem commuting_injections_extend {n : ℕ} (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (hinj : ∀ i, Function.Injective (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) :
    ∃ (Y : Type u) (mY : MeasurableSpace Y),
      letI : MeasurableSpace Y := mY
      StandardBorelSpace Y ∧
      ∃ (A : FreeBorelIntegerAction n Y) (embed : forwardFree f → Y)
        (closed : ∀ (i : Fin n) (x : forwardFree f), f i x.val ∈ forwardFree f),
        Measurable embed ∧ Function.Injective embed ∧
        ∀ (i : Fin n) (x : forwardFree f),
          embed ⟨f i x.val, closed i x⟩ = A.act (integerBasisVector i) (embed x) := by sorry

end BorelGraphMission
