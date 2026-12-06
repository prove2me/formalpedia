-- Prove2me | Theorems.hex_e9.hex_99.Thm_GlobalTheory_CompanionTheory_EllLoc_map_csr_right
-- name    : GlobalTheory.CompanionTheory.EllLoc.map_csr_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:07:58.616075+00:00
-- url     : https://prove2.me/theorems/e999065b-4dbf-5a51-8bdd-0c177d436a94
-- title:
--   Ell Loc: map csr right
-- statement:
--   The Ell Loc construction uses the map csr right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticLocalIdentity.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticLocalIdentity.lean#L16-L23

import Mathlib
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalPointEqMapRational
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticLocalIdentity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllLoc

theorem GlobalTheory.CompanionTheory.EllLoc.map_csr_right {K L : Type} [Field K] [Field L] (φ : K →+* L) (c : K →+* K) (c' : L →+* L)
    (h : ∀ x, φ (c x) = c' (φ x)) (P : K[X]) :
    ((P.map c).reverse).map φ = ((P.map φ).map c').reverse := by sorry
