-- Prove2me | Theorems.hex_f6.hex_b0.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_single_one_mul_idempotent_eq_zero_of_notMem
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.single_one_mul_idempotent_eq_zero_of_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:18:11.107869+00:00
-- url     : https://prove2.me/theorems/f6b03d77-d482-5890-806f-282b476fa816
-- title:
--   Level Group Lemmas: single one mul idempotent eq zero of not Mem
-- statement:
--   The Level Group Lemmas construction uses the single one mul idempotent eq zero of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LawStep.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LawStep.lean#L39-L45

import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Definitions.hex_1d.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_RestrictedBlockMemBlockTriangular
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_af.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_77.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLinF
import Definitions.hex_b9.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LawStep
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
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
open Classical

theorem Formalism.IndefR.Fin.LevelGroupLemmas.single_one_mul_idempotent_eq_zero_of_notMem (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP) (he : e = ∑ PP ∈ P, es PP)
    (hc : e * cA D e = 0) {a : Formalism.L2.DIV.Pl D.host.E} {A : Finset (Formalism.L2.DIV.Pl D.host.E)} (ha : a ∉ A)
    (hsub : insert a A ⊆ P) : sA (belowPl a) (1 : (belowPl a).adicCompletion D.host.F) * epsP A = 0 := by sorry
