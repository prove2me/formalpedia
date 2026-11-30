-- Prove2me | solution 1 for Fpy.equiv_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:52:05.643222+00:00
-- url     : https://prove2.me/submissions/05e0f5a0-0ed9-4db3-a7d5-d9e8a48ba097

import Definitions.hex_28.hex_5f.Def_Fpy_Rewrite_Basic
import Definitions.hex_b7.hex_c3.Def_Fpy_FormatInference_Domain
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Definitions.hex_49.hex_7f.Def_Fpy_Rewrite_Separate
import Theorems.hex_d4.hex_79.Thm_Fpy_AEnv_Holds_mem
import Theorems.hex_97.hex_7d.Thm_Fpy_equiv_reround

set_option autoImplicit true
open Fpy
open Mpfx
variable {L : Signature} {D : FormatDomain} {Φ : Program L} {X : Set Var}
variable {A : Analysis L D}
namespace Fpy
theorem _root_.solution (hA : A.Sound Φ) {Γ : AEnv D} {C' : Val} {r' : Num → Num} {FC : D.Fmt}
    {c : Expr L} {x : Var} {op : L.ArithOp} {ts : List Var} {Fs : List D.Fmt}
    (hc : Denotes Φ c C') (hr' : C'.rnd L = some r') (hFC : A.ctxFmt C' = some FC)
    (hF : FmtsIn Γ ts Fs) (hsub : D.γ (A.arith op Fs) ⊆ D.γ FC) :
    Equiv Φ X Γ (some .real) (.assign x (.arith op (ts.map .var)))
      (.withCtx c (.assign x (.arith op (ts.map .var)))) :=
  equiv_reround hc rfl hr' fun _ _ n hΓ hns hop =>
    ((hA.ctxFmt hFC hr').2 n (hsub (hA.arith (hΓ.mem hF hns) hop))).symm
end Fpy
