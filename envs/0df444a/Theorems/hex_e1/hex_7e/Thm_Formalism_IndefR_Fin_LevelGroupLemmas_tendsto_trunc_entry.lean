-- Prove2me | Theorems.hex_e1.hex_7e.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_tendsto_trunc_entry
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_trunc_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:14.547182+00:00
-- url     : https://prove2.me/theorems/e17e05f2-1128-5b03-9d1d-9eb4c321df23
-- title:
--   Level Group Lemmas: tendsto trunc entry
-- statement:
--   The Level Group Lemmas construction uses the tendsto trunc entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L176-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L176-L192

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Filter Topology Classical
open scoped TensorProduct
open Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_trunc_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) (AE D))
    (hM : ∀ i j, infPart D (M i j - (1 : Matrix (Fin n) (Fin n) (AE D)) i j) = 0) (i j : Fin n) :
    Tendsto (fun A : Finset (HeightOneSpectrum (𝓞 D.host.F)) =>
      ((1 : Matrix (Fin n) (Fin n) (AE D)) + algebraMap (AF D.host.F) (AE D) (idemS A) • (M - 1)) i j) atTop
      (𝓝 (M i j)) := by sorry
