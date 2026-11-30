-- Prove2me | Theorems.hex_de.hex_87.Thm_GlobalTheory_MeasTupleEq_prod_localIndex
-- name    : GlobalTheory.MeasTupleEq.prod_localIndex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:36.783564+00:00
-- url     : https://prove2.me/theorems/de878e2e-6c4b-5f62-9655-d6287dfbce43
-- title:
--   Meas Tuple Eq: prod local Index
-- statement:
--   The Meas Tuple Eq construction uses the prod local Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L136-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L136-L146

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
variable {D : D7} {X : ThetaX D}

theorem GlobalTheory.MeasTupleEq.prod_localIndex {T : ThetaTied D X} {Z : DivX D} {μ : D.what₂.Tup} (e : Z.QPl μ ≃ ramPlaces T μ)
    (he : ∀ x, Z.qv μ x = Ideal.absNorm (e x).1.asIdeal) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS : (↑S : Set _) = ramPlaces T μ) (r d : ℕ) :
    ∏ v ∈ S, (localIndex v r d : ℝ) = ∏ x : Z.QPl μ, parIdx (Z.qv μ x) r d := by sorry
