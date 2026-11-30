-- Prove2me | Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Grow_evalV_finCoord
-- name    : GlobalTheory.Grow.evalV_finCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:36.968076+00:00
-- url     : https://prove2.me/theorems/ecc8779f-d8d6-5b9e-bee2-3b98e69e3858
-- title:
--   Grow: eval V fin Coord
-- statement:
--   The Grow construction uses the eval V fin Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L84-L89

import Mathlib
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.AdelicU (absFin absBar finEmb FvBar compFin compInf htFin htInf normFin)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (infHt finHt finNorm finCoord)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (V : HSp D)

theorem GlobalTheory.Grow.evalV_finCoord (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V) (i j : Fin V.rank)
    (k : Fin (Module.finrank D.host.F D.host.E)) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v (finCoord D (finMat D.sp.cm.sig V.gram g i j) k) =
      (Algebra.TensorProduct.basis (Fv D.host.F v) (Module.finBasis D.host.F D.host.E)).repr
        (compFin D.host.F D.host.E v ((Formalism.L2.Theta.matHom V g).1 i j)) k := by sorry
