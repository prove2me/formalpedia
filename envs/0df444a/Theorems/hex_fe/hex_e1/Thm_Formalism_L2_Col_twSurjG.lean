-- Prove2me | Theorems.hex_fe.hex_e1.Thm_Formalism_L2_Col_twSurjG
-- name    : Formalism.L2.Col.twSurjG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:45:34.454985+00:00
-- url     : https://prove2.me/theorems/fee14b6b-03e0-50d2-b2ee-79d40c41a4bc
-- title:
--   Col: tw Surj G
-- statement:
--   The Col construction uses the tw Surj G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L18-L25

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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

theorem Formalism.L2.Col.twSurjG (σ : X.K →+* ℂ) {m2 : ℕ} (hB : OcbBase Ch sel mu cst m2) {i : ℕ} (hi : i < m2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    (h : AutY X R (i + 1)) (hs : h ∈ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1)) (H : FiniteSumNonzeroLargeDepth Ch sel mu cst i P 1 h) :
    SameDC (Pr := Pr) cst.sharp (i + 1) P.1 1 h := by sorry
