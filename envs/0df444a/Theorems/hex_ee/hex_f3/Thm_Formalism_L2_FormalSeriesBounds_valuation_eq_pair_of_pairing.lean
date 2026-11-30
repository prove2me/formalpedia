-- Prove2me | Theorems.hex_ee.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_pairing
-- name    : Formalism.L2.FormalSeriesBounds.valuation_eq_pair_of_pairing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:58:25.589445+00:00
-- url     : https://prove2.me/theorems/eef3fc3f-0a13-58ed-9596-3544a613a121
-- title:
--   Formal Series Bounds: valuation eq pair of pairing
-- statement:
--   The Formal Series Bounds construction uses the valuation eq pair of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieValU.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieValU.lean#L118-L121

import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValL
import Definitions.hex_0d.hex_fc.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]

theorem Formalism.L2.FormalSeriesBounds.valuation_eq_pair_of_pairing (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (H : ∀ o, (Y.raw (p o)).Hyps V)
    (Ls : LetSys C dd) (n : ℕ) (hP : ProjPullSt Y p) (hT : ∀ o, RawChart.TCoordSt (H o).cartH)
    (h1 : BiaddSt Y p) (h2 : CrossSt Y p) (h3 : PairSt Y p) : ValEqPSt Y p H Ls n := by sorry
