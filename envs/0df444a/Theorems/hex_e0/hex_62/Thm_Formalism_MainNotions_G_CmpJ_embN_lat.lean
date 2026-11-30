-- Prove2me | Theorems.hex_e0.hex_62.Thm_Formalism_MainNotions_G_CmpJ_embN_lat
-- name    : Formalism.MainNotions.G.CmpJ.embN_lat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:36.639846+00:00
-- url     : https://prove2.me/theorems/e062652a-5aef-5236-b35e-81bbdc2fdd1a
-- title:
--   Cmp J: emb N lat
-- statement:
--   The Cmp J construction uses the emb N lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L270-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L270-L294

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
variable {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {i : ℕ} {hi : i ≤ D.R.m} (eY : C.Y i ≃ Fr D i hi)
  {okW : D.what₂.places.Pl → Prop} {Ch : Type} (chOf : C.cls i → Ch)
  {lat : C.cls i → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)}
  (K : ∀ β : Ch, LevelChart D T bad i hi (fun c : {c // chOf c = β} => C.stab i c.1) (fun c => lat c.1))
variable {M eY chOf K}
set_option maxHeartbeats 2000000

theorem Formalism.MainNotions.G.CmpJ.embN_lat (V : ValuationCompatibleChart M eY okW chOf K) (X : ∀ β, DetTw (K β).lev (embT D) (cTw D i)) (w : D.what₂.places.Pl)
    (hw : okW w) (x : (M.lat i).V) :
    x ∈ M.S i w ↔ ∀ (β : Ch) (cl : {c // chOf c = β}) (B : GL (Fin (D.R.N i)) D.host.E),
      IsLocBasis (D.what₂.places.resChar w) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (lat cl.1)) B →
      ∃ Q ∈ IntSpan D w (M.lam i), ∀ z : Fr D i hi,
        embN M eY chOf K β (X β) x cl z =
          ((X β).ch ((K β).y cl) : ℂ) *
            ((∏ τ, (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N i)) D.host.E).1 τ).det ^ (-(cTw D i))) *
              fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (M.lam i))
                (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N i)) D.host.E).1) Q z) := by sorry
