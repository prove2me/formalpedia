-- Prove2me | Theorems.hex_f9.hex_11.Thm_GlobalTheory_HilbAff_representing_qc_qs_loft
-- name    : GlobalTheory.HilbAff.representing_qc_qs_loft
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:57.59505+00:00
-- url     : https://prove2.me/theorems/f9118386-72fe-5afb-b15e-f30832f1d8bc
-- title:
--   Hilb Aff: representing qc qs loft
-- statement:
--   The Hilb Aff construction uses the representing qc qs loft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeRepresentingQcQsFiniteType.lean#L10-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeRepresentingQcQsFiniteType.lean#L10-L105

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_ca.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertChartRepresentableStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHilbertChartBasicNeighbourhoodStatement
import Definitions.hex_ae.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocusStatement
import Definitions.hex_10.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeRepresentingQcQsFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.representing_qc_qs_loft : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Free A B] [Module.Finite A B] (r : ℕ) (H : Scheme.{0})
    (R : (GlobalTheory.HilbAff.functor A B r).RepresentableBy H),
    QuasiCompact (R.homEquiv (𝟙 H)).1 ∧ QuasiSeparated (R.homEquiv (𝟙 H)).1 ∧
      LocallyOfFiniteType (R.homEquiv (𝟙 H)).1 := by sorry
