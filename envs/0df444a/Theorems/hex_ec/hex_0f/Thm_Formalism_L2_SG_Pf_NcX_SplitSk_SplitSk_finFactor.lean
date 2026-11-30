-- Prove2me | Theorems.hex_ec.hex_0f.Thm_Formalism_L2_SG_Pf_NcX_SplitSk_SplitSk_finFactor
-- name    : Formalism.L2.SG.Pf.NcX.SplitSk.SplitSk_finFactor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:36:42.007133+00:00
-- url     : https://prove2.me/theorems/ec0fc284-e5e8-5dab-a68d-ac96ea805527
-- title:
--   Split Sk: Split Sk fin Factor
-- statement:
--   The Split Sk construction uses the Split Sk fin Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplitSk.lean#L87-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplitSk.lean#L87-L135

import Mathlib
import Definitions.hex_bb.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplit
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitSk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {P : Frame E n r}

theorem Formalism.L2.SG.Pf.NcX.SplitSk.SplitSk_finFactor (Λ : Set (Fin n → E)) (μ : Measure (Hsub (Af F) σ J P)) (hμ : μ.IsHaarMeasure)
    (hmulF : ∀ g : HA (Af F) σ J, Measurable (fun h : HA (Af F) σ J => g * h))
    (hK : MeasurableSet (Kf σ J Λ : Set (HA (Af F) σ J))) (c2 : HA (Af F) σ J)
    (x : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E) (hx : c2 • ratTup (F := F) (Af F) (tupH P) = x) :
    ∫⁻ h, (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (c2 * (h : HA (Af F) σ J)) ∂μ =
      μ (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1 x := by sorry
