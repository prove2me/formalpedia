-- Prove2me | Theorems.hex_fc.hex_8b.Thm_GlobalTheory_SqTop_twist_ram_prime_dvd_Qn
-- name    : GlobalTheory.SqTop.twist_ram_prime_dvd_Qn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:05:26.459357+00:00
-- url     : https://prove2.me/theorems/fc8bdde3-9539-5c64-a584-c92fdd0db2c0
-- title:
--   Sq Top: twist ram prime dvd Qn
-- statement:
--   The Sq Top construction uses the twist ram prime dvd Qn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistOnlyRamifiedPlacePrimeResidueDvdNorm.lean#L24-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistOnlyRamifiedPlacePrimeResidueDvdNorm.lean#L24-L60

import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlaces
import Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistOnlyRamifiedPlacePrimeResidueDvdNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SqTop.twist_ram_prime_dvd_Qn : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} (G : GridData Lc sc) {μ₀ : T}, Lc.Is μ₀ → ∀ (i j : Fin D.R.m) (t : T) (w : HeightOneSpectrum (𝓞 D.host.E)), ¬ (Lc.xiH t).UnrAt w → (nuH G μ₀ i j).UnrAt w → ∃ q : ℕ, q.Prime ∧ Nat.card (𝓞 D.host.E ⧸ w.asIdeal) = q ∧ q ∣ GlobalTheory.SqTop.Qn G t ∧ ∃ w' ∈ GlobalTheory.FunObj.locPl G t, Ideal.absNorm w'.asIdeal = q := by sorry
