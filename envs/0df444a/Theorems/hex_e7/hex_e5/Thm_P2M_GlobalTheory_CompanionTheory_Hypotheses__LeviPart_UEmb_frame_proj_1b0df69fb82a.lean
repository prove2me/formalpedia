-- Prove2me | Theorems.hex_e7.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_frame_proj_1b0df69fb82a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_frame_proj_1b0df69fb82a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:41.282561+00:00
-- url     : https://prove2.me/theorems/e7e59c43-e14a-56d2-97db-69853be93a20
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb frame proj 1b0df69fb82a: P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb frame proj 1b0df69fb82a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb frame proj 1b0df69fb82a construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb frame proj 1b0df69fb82a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousConjBlockEmbedding.lean#L124-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousConjBlockEmbedding.lean#L124-L171

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_59.hex_b3.Thm_Formalism_L2_Fam_ThC_embU
import Theorems.hex_4b.hex_12.Thm_Formalism_L2_Fam_ThC_frame_rel
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_Fam_ThC_perp_rel
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb
open Formalism.L2.Fam.ThC (colM colM_vec frameMat_eq frame_rel perp_rel prM coM embU)
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY ind)
open Formalism.UG (cT)
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V} {m : ℕ} {X Y : Matrix (Fin V.rank) (Fin m) D.host.E}
  {T : Finset (Fin m)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_frame_proj_1b0df69fb82a (hCM : IsCMExt D.host.F D.host.E D.sp.cm.sig) (hJ : IsHermND D.sp.cm.sig V.gram)
    (hW : IsWittFrame D.sp.cm.sig V.gram X Y) (hι : HSpace.IsIsomEmb V' V ι)
    (hr : ∀ v : V.V, v ∈ LinearMap.range ι ↔ ∀ i ∈ upTo T, V.hT (V.frame.equivFun.symm fun j => X j i) v = 0 ∧
      V.hT (V.frame.equivFun.symm fun j => Y j i) v = 0) :
    frameMat V V' ι * prM V V' ι = 1 - USplit.P D.sp.cm.sig V.gram X Y (upTo T) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UEmb».«frame_proj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_frame_proj_1b0df69fb82a
