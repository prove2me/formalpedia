-- Prove2me | Theorems.hex_f5.hex_46.Thm_GlobalTheory_LeviIntegral_levi_mulVec_mem
-- name    : GlobalTheory.LeviIntegral.levi_mulVec_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:17:18.007094+00:00
-- url     : https://prove2.me/theorems/f546dcef-b3fb-5877-b5c3-8b80bed9c14a
-- title:
--   Levi Integral: levi mul Vec mem
-- statement:
--   The Levi Integral construction uses the levi mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L242-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L242-L258

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExists
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviIntegral
open scoped Matrix TensorProduct
open Formalism.UG (cT hform)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (sigR inclR JR hR HR HA)
open GlobalTheory.TruncKer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) {V : HSpace E} {L : Submodule (𝓞 E) (Fin V.rank → E)} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.LeviIntegral.levi_mulVec_mem (hsd : IsSelfDualAt hc.sig V.gram L v) (Φ : WittFrame V)
    (he : ∀ i, V.frame.equivFun (Φ.e i) ∈ L) (hf : ∀ i, V.frame.equivFun (Φ.f i) ∈ L)
    {a b : Matrix (Fin (wittIndex V)) (Fin (wittIndex V)) (Fv F v ⊗[F] E)} (ha : ∀ i j, a i j ∈ intLoc F E v)
    (hb : ∀ i j, b i j ∈ intLoc F E v) {y : Fin V.rank → Fv F v ⊗[F] E} (hy : y ∈ GlobalTheory.AdelicU.latLoc F L v) :
    frameLevi (sigR (Fv F v) hc.sig) (JR (F := F) (Fv F v) V.gram) (frameMat (F := F) V (Fv F v) Φ.e)
      (frameMat (F := F) V (Fv F v) Φ.f) a b *ᵥ y ∈ GlobalTheory.AdelicU.latLoc F L v := by sorry
