-- Prove2me | Theorems.hex_df.hex_8c.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_mem_eigSum_of_emb
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.mem_eigSum_of_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:33.15741+00:00
-- url     : https://prove2.me/theorems/df8c3901-f2b6-54a5-83c4-391aedeb700b
-- title:
--   Eigenprojection Matrices: mem eig Sum of emb
-- statement:
--   The Eigenprojection Matrices construction uses the mem eig Sum of emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L435-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L435-L457

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] {I : Type} {N' : ℕ}

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.mem_eigSum_of_emb {n m : ℕ} (N : I → Matrix (Fin n) (Fin n) ℂ) (Nf : I → Matrix (Fin m) (Fin m) ℂ)
    (Φ : Matrix (Fin m) (Fin n) ℂ) (Ψ : Matrix (Fin n) (Fin m) ℂ) (hΨ : Ψ * Φ = 1) (hΦ : ∀ i, Φ * N i = Nf i * Φ)
    (hc : Col.PairComm (linF N)) (hs : Col.SplitOver (linF N)) (hcf : Col.PairComm (linF Nf))
    (C : (I → ℂ) → Prop) {w : Fin n → ℂ} (hw : Φ *ᵥ w ∈ Col.eigSum (linF Nf) C) :
    w ∈ Col.eigSum (linF N) C := by sorry
