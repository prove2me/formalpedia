-- Prove2me | Theorems.hex_e7.hex_c3.Thm_Formalism_L2_Col_stab_pair_dvd_of
-- name    : Formalism.L2.Col.stab_pair_dvd_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:00.638879+00:00
-- url     : https://prove2.me/theorems/e7c32770-41db-59e7-9c42-5c0fed731d0f
-- title:
--   Col: stab pair dvd of
-- statement:
--   The Col construction uses the stab pair dvd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L252-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L252-L253

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.stab_pair_dvd_of {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} (Y : Cpl S) {D : ℕ}
    (h : ∀ d : S.D, Nat.card (MulAction.stabilizer S.G d) ∣ D) (p : Y.Pts) : Nat.card (MulAction.stabilizer S.G p) ∣ D := by sorry
