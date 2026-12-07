-- Prove2me | Theorems.hex_fe.hex_30.Thm_GlobalTheory_TwistTie_exists_psiTie_of_values
-- name    : GlobalTheory.TwistTie.exists_psiTie_of_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:30:09.065264+00:00
-- url     : https://prove2.me/theorems/fe307552-dc9e-5bd7-be78-d8995a359bb2
-- title:
--   Twist Tie: exists psi Tie of values
-- statement:
--   The Twist Tie construction uses the exists psi Tie of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPsiTieOfValues.lean#L147-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPsiTieOfValues.lean#L147-L230

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DetSubMemOfConj
import Definitions.hex_96.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdealStatement
import Definitions.hex_b4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsometryAgreeing
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FunctionFieldAlgClosedLevel
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentWeight
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Definitions.hex_6b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOneStatement
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwistTie
open GlobalTheory.Member GlobalTheory.CharacterFunction
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwistTie.exists_psiTie_of_values (V : HSp D) {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n r : ℕ}
    (d : DeltaDat Xo c n) (hr : V.rank = r) (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (hι : IotaOK Dw V io) (hpq : 1 ≤ Dw.p + Dw.q) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (X₀ : ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (hX₀ : ModelW V hr X₀)
    (hX₀' : X₀.p0 = Dw.q ∧ ∀ τ : D.host.E →+* ℂ, τ ∈ X₀.Ψ ↔ τ (H.rt : D.host.E) = H.rt0) (hx₀ : IsOrthogonalFrame X₀ x₀)
    (hlM : l.M = D.host.g 0 * D.host.g 1) (hFO : FO D ≤ c.F) (hp : d.pd.Prime) (hd : d.IsLev) (hA₂ : d.l₂.A = 1)
    (xi : (AfE D)ˣ →* ℂˣ) (hxi : XiOK D d.pd xi) (U₂ : _) (dict₂ : _)
    (hv : CXiVal V hr c.F.val.toRingHom (Tup := Unit) (fun _ => d) U₂ dict₂ io x₀ fun _ => xi) :
    ∃ ψ, ψ ≠ 1 ∧ d.PsiTie ψ := by sorry
