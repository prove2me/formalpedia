-- Prove2me | Theorems.hex_e3.hex_c6.Thm_GlobalTheory_Orb_orbInt_comp_conjEquiv
-- name    : GlobalTheory.Orb.orbInt_comp_conjEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:20:24.207802+00:00
-- url     : https://prove2.me/theorems/e3c6b8a0-3dc5-51fc-ba45-f01f2bc8eb61
-- title:
--   Orb: orb Int comp conj Equiv
-- statement:
--   The Orb construction uses the orb Int comp conj Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralZeroOfDerivativeAlongConjCurve.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralZeroOfDerivativeAlongConjCurve.lean#L11-L30

import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_76.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralZeroOfDerivativeAlongConjCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Orb
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open scoped ContDiff
open GlobalTheory.AutomorphicL2Unitary Set
open GlobalTheory GlobalTheory.Orb

theorem GlobalTheory.Orb.orbInt_comp_conjEquiv {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] (dh : Measure H)
    [dh.IsHaarMeasure] [dh.IsMulRightInvariant] (γ : H) (dt : Measure (cent γ)) [dt.IsHaarMeasure]
    [dt.IsMulRightInvariant] (g : H) (f : H → ℂ) :
    orbInt dh γ dt (f ∘ conjEquiv g) = orbInt dh γ dt f := by sorry
