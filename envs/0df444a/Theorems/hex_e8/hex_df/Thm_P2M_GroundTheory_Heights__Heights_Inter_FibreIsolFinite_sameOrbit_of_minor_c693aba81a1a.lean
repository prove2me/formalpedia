-- Prove2me | Theorems.hex_e8.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_of_minor_c693aba81a1a
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_of_minor_c693aba81a1a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:18.554264+00:00
-- url     : https://prove2.me/theorems/e8dfdb9c-38cd-5d4a-8cef-cd78d6b07b8d
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit of minor c693aba81a1a: P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit of minor c693aba81a1a
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit of minor c693aba81a1a construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit of minor c693aba81a1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L65-L84

import Mathlib
import Definitions.hex_94.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIsolFinite
import Definitions.hex_68.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVanishNearPoint
import Definitions.hex_8e.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteMapOpen
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_23.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreIsolFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Inter.FibreIsolFinite
variable {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_of_minor_c693aba81a1a {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}
    (hκ : Function.Injective κ) (hvb : ∀ p, (v p).1 = κ p.1)
    (hvr : ∀ q : Σ k', ι' k', q.1 ∈ Set.range κ → q ∈ Set.range v)
    {b : (Σ k', ι' k') → ℂ} (i' : ∀ k', ι' k') (hb : ∀ k', b ⟨k', i' k'⟩ = 1)
    {u : (Σ k, ι k) → ℂ} (j : ∀ k, ι k) (hj : ∀ k, u ⟨k, j k⟩ ≠ 0)
    (hm : ∀ p, b (v p) * u ⟨p.1, j p.1⟩ = b (v ⟨p.1, j p.1⟩) * u p) :
    SameOrbit (fun p => b (v p)) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreIsolFinite».«sameOrbit_of_minor» := P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_of_minor_c693aba81a1a
