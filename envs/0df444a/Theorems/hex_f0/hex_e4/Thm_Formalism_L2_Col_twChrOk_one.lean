-- Prove2me | Theorems.hex_f0.hex_e4.Thm_Formalism_L2_Col_twChrOk_one
-- name    : Formalism.L2.Col.twChrOk_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:05:24.396811+00:00
-- url     : https://prove2.me/theorems/f0e41abd-16f2-50c5-bec5-23dd06d60976
-- title:
--   Col: tw Chr Ok one
-- statement:
--   The Col construction uses the tw Chr Ok one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAux.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAux.lean#L41-L60

import Definitions.hex_6d.hex_5b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwNormLat
import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_4e.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainTwAll
import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Theorems.hex_18.hex_b8.Thm_TwChrOne
import Theorems.hex_11.hex_a2.Thm_TwNormLat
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

theorem Formalism.L2.Col.twChrOk_one {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
    (cst : LocCst X (rowSG Pr sel mu)) (j : ℕ) (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs)
    (hpsi : ∀ x, IntAt P.1 x → cst.psi P x = 1) : TwChrOk Ch sel mu cst j P 1 := by sorry
