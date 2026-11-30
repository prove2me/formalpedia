-- Prove2me | Theorems.hex_de.hex_68.Thm_Formalism_IndefR_NX_psiUTot_single
-- name    : Formalism.IndefR.NX.psiUTot_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:29:10.409147+00:00
-- url     : https://prove2.me/theorems/de681253-8b00-53d1-9109-b2dfb2f8cf38
-- title:
--   NX: psi UTot single
-- statement:
--   The NX construction uses the psi UTot single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L188-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L188-L217

import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX Formalism.L2.Col
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7) (i : D.ntw.Tw) (b : Bool) (k : ℕ)
  (τ : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), (ZMod (D.host.g kv.1))ˣ →* (FractionRing (D.ntw.O i))ˣ)
  (sp : PlE D.host → SplitPlace D.host.E)
open Classical

theorem Formalism.IndefR.NX.psiUTot_single (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (FractionRing (D.ntw.O i))ˣ)
    (hU : D.nexp.U = U D.nd)
    (hψ : ∀ (u : D.nexp.U), D.nexp.psiU i b u = psiUD D i θ b ⟨u.1, by rw [← hU]; exact u.2⟩)
    (kv : Σ kk : Fin 2, D.nd.PlG kk) (Gm : GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
    (hG : IsUniTri D.R.r (Gm : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))) :
    psiUTot D i b (Pi.mulSingle kv Gm) = ((thSide D.host.g θ b kv.1 (Multiplicative.ofAdd (xiRed D kv *
      Formalism.L2.NX.supSum D.R.r (Gm : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))))) :
        (FractionRing (D.ntw.O i))ˣ) : FractionRing (D.ntw.O i)) := by sorry
