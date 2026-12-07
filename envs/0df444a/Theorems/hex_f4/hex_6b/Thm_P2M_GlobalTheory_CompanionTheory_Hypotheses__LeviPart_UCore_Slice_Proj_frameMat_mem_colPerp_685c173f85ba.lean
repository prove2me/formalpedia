-- Prove2me | Theorems.hex_f4.hex_6b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_frameMat_mem_colPerp_685c173f85ba
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_frameMat_mem_colPerp_685c173f85ba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:31.771487+00:00
-- url     : https://prove2.me/theorems/f46b06ca-68bf-5570-b983-619e18b2f200
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj frame Mat mem col Perp 685c173f85ba: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj frame Mat mem
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj frame Mat mem col Perp 685c173f85ba construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj frame Mat mem col Perp 685c173f85ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianFormChangeOfBasisLie.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianFormChangeOfBasisLie.lean#L35-L56

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_80.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianFormChangeOfBasisLie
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice.Proj
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
open scoped GlobalTheory.MixModel
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V} {m : ℕ}
  {X : Matrix (Fin V.rank) (Fin m) D.host.E} {T : Finset (Fin m)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_frameMat_mem_colPerp_685c173f85ba
    (h : ∀ i ∈ upTo T, ∀ v' : V'.V, V.hT (V.frame.equivFun.symm fun j => X j i) (ι v') = 0)
    (y : Fin V'.rank → AF D.host.F ⊗[D.host.F] D.host.E) :
    (adMat D.host.F (frameMat V V' ι)) *ᵥ y ∈ colPerp D.sp.cm.sig V.gram X (upTo T) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«Proj».«frameMat_mem_colPerp» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_frameMat_mem_colPerp_685c173f85ba
