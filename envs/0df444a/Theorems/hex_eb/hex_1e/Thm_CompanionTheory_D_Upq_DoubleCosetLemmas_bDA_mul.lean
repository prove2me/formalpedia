-- Prove2me | Theorems.hex_eb.hex_1e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bDA_mul
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.bDA_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:14.99381+00:00
-- url     : https://prove2.me/theorems/eb1eaab5-135d-5aa7-9d82-593a341d81f6
-- title:
--   Double Coset Lemmas: b DA mul
-- statement:
--   The Double Coset Lemmas construction uses the b DA mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L108-L109

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {F : Type} [Field F] {r d c e : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) F)
  (y : Matrix (Fin (r + c)) (Fin (r + e)) F)

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.bDA_mul : bDA (x * y) = bDA x * bAA y + bDD x * bDA y := by sorry
