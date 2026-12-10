-- Prove2me | Theorems.hex_e3.hex_9f.Thm_Formalism_L2_Col_til_tmv_move
-- name    : Formalism.L2.Col.til_tmv_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T01:07:19.654552+00:00
-- url     : https://prove2.me/theorems/e39fc9cd-b53c-56fc-9507-6ee04efe6080
-- title:
--   Col: til tmv move
-- statement:
--   The Col construction uses the til tmv move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L32-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L32-L77

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.til_tmv_move (hc : CMData F E) {N n : ℕ} (hN : N = n + 1) [NeZero N] [NeZero n] (ST SG : Finset (Pl E))
    (H : Subgroup (GLG E N SG)) (c₀ : DiaG E ST) {pi : 𝓞 E} (h0 : pi ≠ 0)
    (hcP : ∀ P : ST, ((c₀ P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal (cO E pi))
    (hw : ∀ w : SG, pi - 1 ∈ w.1.asIdeal) (hS' : DecoPtSurj hc n (∅ : Finset (Pl E)) SG) (hS : DecoPtSurj hc N ST SG)
    (d' : DecoSet E n ∅ SG) (e : DecoSet E N ST SG) (a : UF E N × H)
    (ha : a • e = (DecoSet.tilH (ST := ST) hN pi d').res (Finset.Subset.refl _)) :
    ∃ κ : levU hc N ST SG H, levRed hc N ST SG H κ = a.2 ∧
      ∀ g : GL (Fin N) (E ⊗[F] Formalism.L2.Herm.Af F),
        g.1 * (LinearMap.toMatrix' (padL E n N)).map (iA F E) =
          (LinearMap.toMatrix' (padL E n N)).map (iA F E) * (ptOfD hc n ∅ SG 1 d').1.1 →
        g.1 *ᵥ (fun j => iA F E ((Pi.single (lastIdx N) (algebraMap (𝓞 E) E pi) : Fin N → E) j)) =
          (fun j => iA F E ((Pi.single (lastIdx N) (algebraMap (𝓞 E) E pi) : Fin N → E) j)) →
        bc (iA F E) ((ratEquiv hc N).symm a.1).1 * (ptOfD hc N ST SG c₀ e).1 = g * κ.1 := by sorry
