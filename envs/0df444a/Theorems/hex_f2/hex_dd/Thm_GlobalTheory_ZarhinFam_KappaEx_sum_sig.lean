-- Prove2me | Theorems.hex_f2.hex_dd.Thm_GlobalTheory_ZarhinFam_KappaEx_sum_sig
-- name    : GlobalTheory.ZarhinFam.KappaEx.sum_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:16:52.645233+00:00
-- url     : https://prove2.me/theorems/f2dd320a-1ee9-50a1-80d1-374a4e40fb79
-- title:
--   Kappa Ex: sum sig
-- statement:
--   The Kappa Ex construction uses the sum sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinSymplecticTransfer.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinSymplecticTransfer.lean#L46-L47

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_c6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinSymplecticTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.KappaEx

theorem GlobalTheory.ZarhinFam.KappaEx.sum_sig {β : Type} [AddCommMonoid β] (g : Fin 4 ⊕ Fin 4 → β) : ∑ k, g (sig k) = ∑ s, g s := by sorry
