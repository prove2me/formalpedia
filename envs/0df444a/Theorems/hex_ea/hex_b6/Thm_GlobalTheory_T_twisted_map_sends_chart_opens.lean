-- Prove2me | Theorems.hex_ea.hex_b6.Thm_GlobalTheory_T_twisted_map_sends_chart_opens
-- name    : GlobalTheory.T.twisted_map_sends_chart_opens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:54.588482+00:00
-- url     : https://prove2.me/theorems/eab6d1f6-c1ee-589a-bdc4-dbe5e60c3d09
-- title:
--   T: twisted map sends chart opens
-- statement:
--   The T construction uses the twisted map sends chart opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedMapSendsChartOpensStatement.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedMapSendsChartOpensStatement.lean#L11-L21

import Mathlib
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpens
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_22.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpensStatement
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_map_sends_chart_opens : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l' : Level H) (Xo : Moduli D l)
    (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F)
    (β' : O' →+* c'.F) (Z : Model Xo c β) (Z' : Model Xo' c' β') (σ : 𝓞 E ≃+* 𝓞 E) (π : Z'.X ⟶ Z.X)
    (mu : TwMap σ Z'.t Z.t π), σ H.w0 = H.w0 → ∀ (M : GlobalTheory.Reg.MChart Z) (U' : Z'.X.Opens) (hU' : IsAffineOpen U'),
    U' ≤ π ⁻¹ᵁ M.U → ∃ (v₀ : Fin M.n → (Sp (DualNumber Γ(Z'.X, U')) ⟶ Z'.t.G.left))
      (ρ : 𝓞 E → Matrix (Fin M.n) (Fin M.n) Γ(Z'.X, U')),
      ∀ (R' : Type) [CommRing R'] (f : Γ(Z'.X, U') →+* R') (t' : SAB H (Sp R'))
        (m : SABMap t' Z'.t (spMap f ≫ hU'.fromSpec)), ∃ v' : Fin M.n → (epsR R' ⟶ t'.G),
        (∀ j, (v' j).left ≫ m.φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ v₀ j) ∧ IsLieBasis v' ∧
          ∀ a j, IsLieComb (fun i => f (ρ a i j)) v' (v' j ≫ t'.act.act a) := by sorry
