-- Prove2me | Theorems.hex_f9.hex_68.Thm_LateralTheory_E_HalfDegreeVanishing_secondBlockUnimodularLocus_inclusion_mono
-- name    : LateralTheory.E.HalfDegreeVanishing.secondBlockUnimodularLocus_inclusion_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:27.13903+00:00
-- url     : https://prove2.me/theorems/f9688f40-f6a6-54e3-bc27-c96a5dbb8d79
-- title:
--   Half Degree Vanishing: second Block Unimodular Locus inclusion mono
-- statement:
--   The Half Degree Vanishing construction uses the second Block Unimodular Locus inclusion mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L125-L130

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))

theorem LateralTheory.E.HalfDegreeVanishing.secondBlockUnimodularLocus_inclusion_mono : Mono (f2 V W) := by sorry
