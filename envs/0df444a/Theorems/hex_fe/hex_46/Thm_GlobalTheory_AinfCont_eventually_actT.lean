-- Prove2me | Theorems.hex_fe.hex_46.Thm_GlobalTheory_AinfCont_eventually_actT
-- name    : GlobalTheory.AinfCont.eventually_actT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:47.327051+00:00
-- url     : https://prove2.me/theorems/fe462383-ea20-54b3-ac51-ca14bb7c997b
-- title:
--   Ainf Cont: eventually act T
-- statement:
--   The Ainf Cont construction uses the eventually act T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOrbitOfEventually.lean#L207-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOrbitOfEventually.lean#L207-L216

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter
open GlobalTheory GlobalTheory.AinfCont
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AinfCont.eventually_actT {G Qp LL O : Type} [Group G] [TopologicalSpace G] [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    (T : LocLat G Qp LL O) (c : O) (hc : ∀ᶠ z in 𝓝 (0 : LL), ∃ o : O, z = algebraMap O LL (c * o))
    (t : ↥T.L.T) : ∀ᶠ g in 𝓝 (1 : G), ∃ y, actT T.L g t - t = c • y := by sorry
