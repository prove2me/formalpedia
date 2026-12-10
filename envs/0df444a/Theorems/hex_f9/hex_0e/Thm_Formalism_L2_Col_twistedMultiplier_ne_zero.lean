-- Prove2me | Theorems.hex_f9.hex_0e.Thm_Formalism_L2_Col_twistedMultiplier_ne_zero
-- name    : Formalism.L2.Col.twistedMultiplier_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:38:37.606567+00:00
-- url     : https://prove2.me/theorems/f90e3f1e-8bbe-5d30-b14e-04d0e93ccc1c
-- title:
--   Col: twisted Multiplier ne zero
-- statement:
--   The Col construction uses the twisted Multiplier ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingNonvanishingDoubleCosetHolds.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingNonvanishingDoubleCosetHolds.lean#L34-L39

import Definitions.hex_d2.hex_5c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwistedEisensteinNonvanishing
import Definitions.hex_ec.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwFinal
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Theorems.hex_cb.hex_e4.Thm_TwistedEisensteinNonvanishing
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
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}

theorem Formalism.L2.Col.twistedMultiplier_ne_zero (G : ChGlob X R.m) (i : ℕ) (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs) : twMuq Ch sel mu G (i + 1) P ≠ 0 := by sorry
