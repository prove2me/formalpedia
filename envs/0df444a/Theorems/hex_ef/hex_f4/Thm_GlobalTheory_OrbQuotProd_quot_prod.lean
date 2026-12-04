-- Prove2me | Theorems.hex_ef.hex_f4.Thm_GlobalTheory_OrbQuotProd_quot_prod
-- name    : GlobalTheory.OrbQuotProd.quot_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:47:11.403302+00:00
-- url     : https://prove2.me/theorems/eff4c802-fbe6-5146-ba01-12ab40b6388b
-- title:
--   Orb Quot Prod: quot prod
-- statement:
--   The Orb Quot Prod construction uses the quot prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealOrbitalIntegralHsNormEqProdLocal.lean#L79-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealOrbitalIntegralHsNormEqProdLocal.lean#L79-L137

import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotentStatement
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariantStatement
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealOrbitalIntegralHsNormEqProdLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
open scoped InnerProductSpace NNReal

theorem GlobalTheory.OrbQuotProd.quot_prod {ι : Type} [Fintype ι] {n : ℕ} (ε : ι → Fin n → Bool) (R : ∀ i, Subgroup (Formalism.REAL.UJ (ε i)))
    (μl νl : ∀ i, Measure (Formalism.REAL.UJ (ε i))) (ν : Measure (∀ i, Formalism.REAL.UJ (ε i)))
    (hR : ∀ i, IsClosed (R i : Set (Formalism.REAL.UJ (ε i))))
    (hH : ∀ i, IsHaarLoc (R i : Set (Formalism.REAL.UJ (ε i))) (μl i))
    (hr : ∀ i, ∀ s ∈ R i, (μl i).map (fun x => x * s) = μl i) (hQl : ∀ i, IsQuotLoc (μl i) (νl i))
    (hQ : ∀ f : (∀ i, Formalism.REAL.UJ (ε i)) → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂(Measure.pi fun i => Formalism.REAL.muG (ε i)) = ∫⁻ x, ∫⁻ s, f (s * x) ∂(Measure.pi μl) ∂ν) :
    (∀ F : ∀ i, Formalism.REAL.UJ (ε i) → ℝ≥0∞, (∀ i, Measurable (F i)) → (∀ i, ∀ s ∈ R i, ∀ x, F i (s * x) = F i x) →
      ∫⁻ x, ∏ i, F i (x i) ∂ν = ∏ i, ∫⁻ x, F i x ∂(νl i)) ∧
    (∀ F : ∀ i, Formalism.REAL.UJ (ε i) → ℂ, (∀ i, Measurable (F i)) → (∀ i, ∀ s ∈ R i, ∀ x, F i (s * x) = F i x) →
      ∫ x, ∏ i, F i (x i) ∂ν = ∏ i, ∫ x, F i x ∂(νl i)) := by sorry
