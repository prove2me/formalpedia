-- Prove2me | Theorems.hex_e4.hex_7a.Thm_Formalism_L2_Col_twAn_qpow_mul
-- name    : Formalism.L2.Col.twAn_qpow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:18:26.958554+00:00
-- url     : https://prove2.me/theorems/e47a7f56-4f47-5f57-b18c-63bbd7f032e2
-- title:
--   Col: tw An qpow mul
-- statement:
--   The Col construction uses the tw An qpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L459-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L459-L464

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.twAn_qpow_mul {P : HeightOneSpectrum (𝓞 X.E)} {a b : ℕ} (hab : a ≤ b) {z : X.E} (h : IntAt P ((qOf P : X.E) ^ a * z)) :
    IntAt P ((qOf P : X.E) ^ b * z) := by sorry
