-- Prove2me | Theorems.hex_f5.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mix_obj
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.mix_obj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:32.941084+00:00
-- url     : https://prove2.me/theorems/f5903f7a-1730-5064-9104-2e22be328c49
-- title:
--   Tor: mix obj
-- statement:
--   The Tor construction uses the mix obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/MixCore.lean#L279-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/MixCore.lean#L279-L343

import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
set_option maxHeartbeats 800000

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.mix_obj (hG : GlobalFnsSt) {D : Datum H} {l : Level H} {B : Type} [CommRing B] {b₀ : Base l B} {s₀ : S ⟶ Sp B}
    (o : Obj D l b₀ s₀) {R : Type} [CommRing R] {x₀ : Sp R ⟶ S} {π : 𝓞 E} {g n : ℕ} (hπ : π * H.bar π = g) (hM : l.M = g * n)
    (hle : l.Mb ≤ Ideal.span {H.bar π}) {s : LB.Sec (LPow o.t.G o.t.PP.L 1 (Over.mk x₀))} {t t₁ b : Over.mk x₀ ⟶ o.t.G}
    {F : LB.Sec (LPow o.t.G o.t.PP.L ((l.M : ℤ) ^ 2) (Over.mk x₀))}
    {hh : LB.Sec (LPow o.t.G o.t.PP.L ((g * n ^ 2 : ℕ) : ℤ) (Over.mk x₀))}
    (hb : ∀ a ∈ Ideal.span {H.bar π}, b ≫ o.t.act.act a = 1) (ht : t = (b ≫ o.t.act.act π) ^ n * t₁)
    (hF : VtOver o.t.PP l.M (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) s t F)
    (hH : MixedOver o.t.PP (o.t.act.act π) n (g * n ^ 2) (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) s t₁ b hh) :
    EndPull o.t.PP (o.t.act.act (H.bar π)) ((l.M : ℤ) ^ 2) ((g * n ^ 2 : ℕ) : ℤ) hh F := by sorry
