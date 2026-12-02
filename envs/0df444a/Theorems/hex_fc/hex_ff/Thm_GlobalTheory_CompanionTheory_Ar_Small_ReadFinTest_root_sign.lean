-- Prove2me | Theorems.hex_fc.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_root_sign
-- name    : GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.root_sign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:22.964069+00:00
-- url     : https://prove2.me/theorems/fcff4347-88a0-556e-b8c5-042f03b43449
-- title:
--   Read Fin Test: root sign
-- statement:
--   The Read Fin Test construction uses the root sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsAlgPtOff.lean#L140-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsAlgPtOff.lean#L140-L159

import Mathlib
import Definitions.hex_6f.hex_f9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest
open MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec ramOverZ)
open GlobalTheory.CompanionTheory.Ar.Ref (pjSys UnifAll)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}

theorem GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.root_sign (Or : RootOrigin Y S RM Fx) (ρ : RootIx D) (q : Cpt Or.𝔐.ξ) (ch : ∀ k, RM.ι k)
    (hq : InChart Or.𝔐.ξ (fun c' : (k : RM.K) → RM.ι k => ∏ k, RM.y ⟨k, c' k⟩) ch q) {s : RM.Ω}
    (hs : ((Or.𝔐.V (HodgeCpt.rootIdx D ρ).1).gr (Or.Fl.b (HodgeCpt.rootIdx D ρ).1)
      (HodgeCpt.rootIdx D ρ).2).IsGenAt q s) :
    ∃ r ∈ regAt Or.𝔐.ξ q,
      (s⁻¹ ^ HodgeCpt.rootSgn D ρ) * r = (Or.e ρ)⁻¹ / ∏ k, RM.y ⟨k, ch k⟩ ^ RM.xdeg ρ k := by sorry
