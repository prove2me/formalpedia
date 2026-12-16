-- Prove2me | Theorems.hex_fe.hex_47.Thm_GlobalTheory_TorRef_traitOrd_of_traitOrdPt
-- name    : GlobalTheory.TorRef.traitOrd_of_traitOrdPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:19.429618+00:00
-- url     : https://prove2.me/theorems/fe470226-2a1c-51b4-a296-7bda3224fd82
-- title:
--   Tor Ref: trait Ord of trait Ord Pt
-- statement:
--   The Tor Ref construction uses the trait Ord of trait Ord Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraitOrdOfTraitOrdPt.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraitOrdOfTraitOrdPt.lean#L22-L24

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.TorRef.traitOrd_of_traitOrdPt {φ : InvFun (𝓞 E)} {Z : Model Xo c β} {U : Z.X.Opens} {f : Γ(Z.X, U)}
    (h : ∀ x ∈ U, TraitOrdPt φ Z U f x) : TraitOrd φ Z U f := by sorry
