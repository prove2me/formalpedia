-- Prove2me | Theorems.hex_fe.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_unit_bound
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.unit_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:54.218439+00:00
-- url     : https://prove2.me/theorems/fe426c1b-f0bc-5d3f-b664-b6e0e8782155
-- title:
--   Stab Fin: unit bound
-- statement:
--   The Stab Fin construction uses the unit bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L150-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L150-L215

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.unit_bound (W : Formalism.BasicNotions.HSpace E) (σ' : E →+* E) (hσ : ∀ a, σ' a = star a)
    (hτs : ∀ τ : E →+* ℂ, ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hW : W.SigOK) (hsig : ∀ τ, W.sig τ = (W.rank, 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Formalism.UG.UJ σ' W.gram, ∀ (τ : E →+* ℂ) i j,
      ‖τ ((u : Matrix (Fin W.rank) (Fin W.rank) E) i j)‖ ≤ B := by sorry
