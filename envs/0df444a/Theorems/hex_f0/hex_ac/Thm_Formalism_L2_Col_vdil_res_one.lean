-- Prove2me | Theorems.hex_f0.hex_ac.Thm_Formalism_L2_Col_vdil_res_one
-- name    : Formalism.L2.Col.vdil_res_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:46:34.638869+00:00
-- url     : https://prove2.me/theorems/f0acb3f6-f91f-5f7a-9dbb-dcebe540f90b
-- title:
--   Col: vdil res one
-- statement:
--   The Col construction uses the vdil res one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L151-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L151-L171

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
omit h

theorem Formalism.L2.Col.vdil_res_one {P : Pl E} (hov : IsOver v P) (j : Fin n)
    (hm : afsplitIE v ((1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j) ∈ Formalism.L2.Herm.intAf F E) :
    resS F P ⟨afsplitIE v ((1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j), hm⟩ = if j = lastIdx n then 1 else 0 := by sorry
