-- Prove2me | Theorems.hex_f6.hex_2c.Thm_GlobalTheory_AnPer_PerExist_Pt_mono
-- name    : GlobalTheory.AnPer.PerExist.Pt.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:13.607535+00:00
-- url     : https://prove2.me/theorems/f62ce3f5-8a54-492e-9ee9-60565dfda2b3
-- title:
--   Pt: mono
-- statement:
--   The Pt construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsExistAffineZeroSection.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsExistAffineZeroSection.lean#L36-L47

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_f9.hex_81.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FamUnif
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodCohomologyClassOfRichBasedStatement
import Definitions.hex_fd.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointHol
import Definitions.hex_c3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsExistAffineZeroSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace CategoryTheory AlgebraicGeometry GlobalTheory.CatCoh GlobalTheory.Cris
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.PerExist
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
  {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B} {σ : B →+* Hol F.V}

theorem GlobalTheory.AnPer.PerExist.Pt.mono {u : Unif F s σ} {W W' : Opens (Tot I g)} (hW : W' ≤ W) (h : Pt u W) : Pt u W' := by sorry
