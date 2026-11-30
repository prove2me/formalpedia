-- Prove2me | Theorems.hex_fa.hex_66.Thm_Formalism_L2_SG_Pf_NcX_LT_WSp_witt_split
-- name    : Formalism.L2.SG.Pf.NcX.LT.WSp.witt_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:36:28.263452+00:00
-- url     : https://prove2.me/theorems/fa66f38a-2270-5579-b629-54e60041275d
-- title:
--   WSp: witt split
-- statement:
--   The WSp construction uses the witt split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXWSp.lean#L67-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXWSp.lean#L67-L213

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXGLP
import Definitions.hex_ed.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXWSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.WSp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.SG.Pf.NcX.LT.WSp.witt_split (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsHermND σ J)
    (v : HeightOneSpectrum (𝓞 F)) (π₁ π₂ : Fv F v ⊗[F] E →+* Fv F v)
    (hσ1 : ∀ s, π₁ (sigR (Fv F v) σ s) = π₂ s) (hσ2 : ∀ s, π₂ (sigR (Fv F v) σ s) = π₁ s)
    (hinj : ∀ s t, π₁ s = π₁ t → π₂ s = π₂ t → s = t)
    (hsur : ∀ p q : Fv F v, ∃ s, π₁ s = p ∧ π₂ s = q) {m : ℕ} (X Y : TupV (E := E) v n m)
    (hX : LinearIndependent (Fv F v ⊗[F] E) X) (hY : LinearIndependent (Fv F v ⊗[F] E) Y)
    (hG : gramR (Fv F v) σ J X = gramR (Fv F v) σ J Y) : ∃ g : HA (Fv F v) σ J, g • X = Y := by sorry
