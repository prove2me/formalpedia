-- Prove2me | Theorems.hex_f0.hex_8c.Thm_MohP3_Summary_H1_expanded
-- name    : MohP3.Summary.H1_expanded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T22:41:59.377557+00:00
-- url     : https://prove2.me/theorems/f08c221c-aa84-4e99-bd3f-7292b5dfa4fa
-- title:
--   Summary: H1 expanded
-- statement:
--   The full expanded form of `H1`, as recorded in `witnesses.txt`.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3.lean#L78-L85
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3.lean#L78-L85

module
public import Definitions.hex_a6.hex_db.Def_MohP3_Defs
public import Definitions.hex_48.hex_77.Def_MohP3_Certificate
public import Definitions.hex_d7.hex_b3.Def_MohP3_Independence
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Definitions.hex_e5.hex_3a.Def_MohP3_Kernel
public import Definitions.hex_3f.hex_86.Def_MohP3_Global
public import Definitions.hex_5e.hex_b1.Def_MohP3_FormalLocal
public import Definitions.hex_46.hex_32.Def_MohP3_Order
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
public import Definitions.hex_a7.hex_35.Def_MohP3_Generation
public import Definitions.hex_af.hex_42.Def_MohP3_IndependenceK
public import Definitions.hex_08.hex_01.Def_MohP3_GlobalK
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_e7.hex_9f.Def_MohP3_Height
public import Definitions.hex_d7.hex_a9.Def_MohP3_MvPowerSeriesAux
public import Definitions.hex_da.hex_92.Def_MohP3_HeightLocal
public import Definitions.hex_8c.hex_1e.Def_MohP3_HeightK
public import Definitions.hex_0f.hex_db.Def_MohP3_HilbertBurch
public import Definitions.hex_b3.hex_cd.Def_MohP3
public import Theorems.hex_34.hex_cd.Thm_MohP3_Gen_H1_expanded
public import Theorems.hex_0e.hex_f7.Thm_MohP3_H1_expanded

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3 MohP3.Summary

theorem MohP3.Summary.H1_expanded : H1 =
    128*x^7*y*z^3 - 272*x^6*y^3*z^2 - 128*x^5*y^5*z^6
    + 120*x^5*y^5*z - 24*x^5 + 16*x^4*y^7*z^5
    + 208*x^4*y^2*z^4 + 40*x^3*y^9*z^4 - 394*x^3*y^4*z^3
    - 144*x^2*y^6*z^7 + 291*x^2*y^6*z^2 + 177*x^2*y*z
    + 90*x*y^8*z^6 + 144*x*y^3*z^5 - 234*x*y^3
    + 81*y^10*z^5 - 162*y^5*z^4 + 81*z^3 := by sorry
