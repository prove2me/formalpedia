-- Prove2me | Theorems.hex_df.hex_f1.Thm_UpperTheory_N_invariants_killed_over_cyclotomic_subfield_of_admissible
-- name    : UpperTheory.N.invariants_killed_over_cyclotomic_subfield_of_admissible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:19:44.012132+00:00
-- url     : https://prove2.me/theorems/dff1f0bf-218b-59bb-be38-0d7458ac5dc3
-- title:
--   N: invariants killed over cyclotomic subfield of admissible
-- statement:
--   The N construction uses the invariants killed over cyclotomic subfield of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/InvariantsKilledOverCyclotomic.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/InvariantsKilledOverCyclotomic.lean#L14-L40

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Definitions.hex_a8.hex_8e.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.N.invariants_killed_over_cyclotomic_subfield_of_admissible (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (hW : ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
      EmbeddingTypeJumps.WachHypothesisLocal (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((F l).E K s LL h).tie)
    (hH0 : ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (M0 h0 : ℕ)
      (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)),
      LocalSituation.HypW (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((F l).E K s LL h).tie T M0 h0 →
      (∀ τ, ¬ IsJumpV ((D.loc l).PD K) T.ρ τ 0) → ∀ x : T.V ⧸ T.L.T, (∀ g, actD T.L g x = x) →
      ((((D.loc l).PD K).p : ↥(OL LL)) ^ LocalSituation.cLL l (LocalSituation.mN l s (M0 + h0))
        (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K (LocalSituation.mN l s (M0 + h0)))) - padicValNat l (Module.finrank ℚ_[l] ↥K.1))
        (LocalSituation.Jset (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) T) 0 1) • x = 0)
    (hres : ElementDenominator.CrystallineRestrictionToExtension D.loc)
    (hF : ∀ K LL : FinExt l, TruncatedSeriesCountingIdentities.FontaineAt ((D.loc l).PD K) ↥LL.1 ↥(OL LL)) : InvariantsKilledOverCyclotomic (D.loc l) := by sorry
