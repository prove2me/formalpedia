-- Prove2me | Theorems.hex_ed.hex_5e.Thm_HeightCancellation_G_frame_up
-- name    : HeightCancellation.G.frame_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:49:12.313572+00:00
-- url     : https://prove2.me/theorems/ed5eb933-49ec-578c-878e-d21274bf41a1
-- title:
--   G: frame up
-- statement:
--   The G construction uses the frame up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/DetInvNe.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/DetInvNe.lean#L173-L177

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x} {tie : FlagTie M 𝔐} {𝔐' : HodgeCpt Y S y}
  {Fl : 𝔐'.Flag} {pr : 𝔐'.X ⟶ 𝔐.X} {j : 𝔐.Li →+ 𝔐'.Li} {F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk}

theorem HeightCancellation.G.frame_up (ht : Tot tie 𝔐' Fl pr j) {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐'.X} (s : CMType H ⊕ CMType H) {r : ℕ}
    {b : Fin r → 𝔐.Li} (hb : (𝔐.V s).IsFrameAt b ⟨centre (z ≫ pr), 𝔐.all _⟩) :
    (𝔐'.V s).IsFrameAt (fun a => j (b a)) ⟨centre z, 𝔐'.all _⟩ := by sorry
