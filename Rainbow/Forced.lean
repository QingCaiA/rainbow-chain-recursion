import Rainbow.Low
import Rainbow.Trade
import Rainbow.Quotas
import Rainbow.Simultaneous
open Finset Filter
namespace Rainbow.Nested
open Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T : Finset V} {B D : Finset C} {b A d r k : ℕ}

noncomputable def fee := quadratic (rootRate 15) + 7*logarithmic (rootRate 15) + 8000
noncomputable def factor (h : ℕ) := 8*(400*fee + 2001 + 40*h^3)

lemma sparse (H : Caps c S B b A) (no : ¬ Link c S (roots c S))
    (row : ∀ v ∈ T, (nbr c T B v).card ≤ d)
    (bd : b ≤ d) (ba : b ≤ A) (lim : S.card*A*d ≤ (d*b)^2)
    (sq : S.card^2*b ≤ b^4) (sd : S.card ≤ A)
    (logs : (A:ℝ)*(1+Real.log S.card) ≤ 7*(b:ℝ)^2) (sub : T ⊆ S) :
    mass c T B ≤ fee*(d*b) := by
  obtain ⟨F,size,h⟩ := barriers H.sym no
  let R := roots c S
  let X := T \ R
  let Y := T ∩ R
  have xt : X ⊆ T := sdiff_subset
  have xs := xt.trans sub
  have nc (v) (hv : v ∈ X) (p : RootSupply c X v 15) : False :=
    (mem_sdiff.mp hv).2 (root_mem.mpr ⟨xs hv,supply H.sym (supply_mono p xs)⟩)
  have lower := no_roots (H.sub xs Subset.rfl) (by decide : 3 ≤ 15) nc ba
    (fun i hi => (mass_mono xs Subset.rfl).trans (H.small _ hi))
    ((card_le_card xs).trans (sd.trans H.sq))
    ((Nat.mul_le_mul_right b (Nat.pow_le_pow_left (card_le_card xs) 2)).trans sq)
  have lx := (mul_le_mul_of_nonneg_left (add_le_add_left (logCard_mono xs) 1)
    (Nat.cast_nonneg (α:=ℝ) A)).trans logs
  have low : mass c X B ≤ (quadratic (rootRate 15)+7*logarithmic (rootRate 15))*(d*b) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have db : (b:ℝ)^2 ≤ d*b := by exact_mod_cast (show b^2 ≤ d*b by rw [pow_two];gcongr)
    linarith only [lower,mul_le_mul_of_nonneg_left lx
      (Nat.cast_nonneg (α:=ℝ) (logarithmic (rootRate 15))),
      mul_le_mul_of_nonneg_left db
        (by positivity : (0:ℝ) ≤ (quadratic (rootRate 15):ℝ)+7*(logarithmic (rootRate 15):ℝ))]
  have wt : Walls c T Y F := by
    intro v hv u hu z hz r e
    exact h v (sub hv) u (sub hu) z (sub hz)
      (r.imp (fun n a => n (mem_inter.mpr ⟨hv,a⟩)) (fun p => p.imp
        (fun a => (mem_inter.mp a).2) (fun a => (mem_inter.mp a).2)))
      ⟨sub e.left,sub e.right,e.vl,e.vr,e.lr,e.spokes,e.first,e.second⟩
  have inc := lowIncidence (H.sub sub Subset.rfl) (show Y ⊆ T from inter_subset_left)
    wt size row bd (le_trans (by gcongr) lim) (le_trans (by gcongr) sq) ((card_le_card sub).trans sd)
  have eq : T \ X = Y := by ext; simp only [X,Y,mem_sdiff,mem_inter];tauto
  have m := mass_drop H.sym B xt
  rw [eq] at m
  unfold fee
  linarith only [m,inc,low]

lemma forceMany (H : Caps c S B b A) (no : ¬ Link c S (roots c S))
    (p : ℕ) (bd : b ≤ d) (ba : b ≤ A)
    (lim : S.card*A*d ≤ (d*b)^2) (sq : S.card^2*b ≤ b^4) (sd : S.card ≤ A)
    (logs : (A:ℝ)*(1+Real.log S.card) ≤ 7*(b:ℝ)^2)
    (large : fee*(400*d*b) + 2*(p*S.card) < mass c S B) :
    p ≤ (tall c S B d).card := by
  by_contra! few
  let T := S \ tall c S B d
  have row (v) (hv : v ∈ T) : (nbr c T B v).card ≤ 400*d := by
    obtain ⟨vs,out⟩ := mem_sdiff.mp hv
    exact (card_le_card (filter_subset_filter _ (show T ⊆ S from sdiff_subset))).trans
      (le_of_not_gt (fun a => out (mem_filter.mpr ⟨vs,a⟩)))
  have z := sparse H no row (by omega) ba (by
    linarith only [lim,Nat.zero_le (S.card*A*d)]) sq sd logs sdiff_subset
  have m := mass_drop H.sym B (show T ⊆ S from sdiff_subset)
  have f : S \ T ⊆ tall c S B d := by
    intro x hx
    by_contra out
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,out⟩)
  have bound : (∑ x ∈ S \ T, (nbr c S B x).card) ≤ p*S.card := by
    have h := sum_le_sum (s:=S \ T) fun x _ => show (nbr c S B x).card ≤ S.card from card_filter_le _ _
    rw [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ ((card_le_card f).trans few.le))
  omega

set_option maxHeartbeats 800000 in
theorem forceAt (h : ℕ) (hh : 3 ≤ h) (pr : 1 ≤ r) (kr : factor h*r^5 ≤ k) (nk : 2*k ≤ r^6) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (r^6).choose 2 ∧
      (∃ c : Fin (r^6) → Fin (r^6) → Fin k, Matches e c) ∧
      ∀ c : Fin (r^6) → Fin (r^6) → Fin k, Matches e c → Link c (layer c h univ h) (roots c (layer c h univ h)) := by
  have big : (400*fee+2001+40*h^3)*r^5 ≤ k/4 := (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by
    unfold factor at kr
    linarith only [kr,Nat.zero_le (h^3*r^5),Nat.zero_le (fee*r^5),Nat.zero_le (r^5)])
  have r5 : 2*r^5 ≤ k := by
    unfold factor at kr
    linarith only [kr,Nat.zero_le (h^3*r^5),Nat.zero_le (fee*r^5),Nat.zero_le (r^5)]
  have rp : 0 < r^5 := by positivity
  have hk : 1 ≤ k := by omega
  have ab : r^4 ≤ r^5 := Nat.pow_le_pow_right pr (by decide)
  obtain ⟨e,B,D,sum,cap,mid,tiny,mb,md⟩ := ChainRate.distribute_two k (r^6) (r^4) (r^5) ab hk nk (by omega)
  refine ⟨e,sum,any_budget hk e sum,?_⟩
  rintro c ⟨sc,m⟩
  have ceiling : (r^6)^2/k+1 ≤ r^7 := by
    have pos : 0 < r^7 := by positivity
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mpr (by
      linarith only [Nat.mul_le_mul_left (r^7) r5,show 0<r^12 by positivity]))
  have all (i) : mass c univ {i} ≤ 2*r^7 :=
    (m i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans ceiling))
  have H : Caps c univ B (r^5) (r^7) := ⟨sc,rp,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),
    all,fun i hi => (m i).le.trans (Nat.mul_le_mul_left _ (mid i hi))⟩
  have K : Caps c univ D (r^4) (r^7) := ⟨sc,show 0 < r^4 by positivity,by rw [← pow_mul];exact Nat.pow_le_pow_right pr (by decide),
    all,fun i hi => (m i).le.trans (Nat.mul_le_mul_left _ (tiny i hi))⟩
  have V : (univ : Finset (Fin (r^6))).card = r^6 := by simp
  have sd : (univ : Finset (Fin (r^6))).card ≤ r^7 := V.le.trans (Nat.pow_le_pow_right pr (by decide))
  have logs : ((r^7:ℕ):ℝ)*(1+Real.log ((univ : Finset (Fin (r^6))).card)) ≤ 7*((r^4:ℕ):ℝ)^2 := by
    rw [V]
    push_cast
    have p : 0 < (r:ℝ) := by positivity
    have log := Real.log_le_sub_one_of_pos p
    rw [Real.log_pow]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left log (by positivity : (0:ℝ) ≤ (r:ℝ)^7),
      show 0<(r:ℝ)^7 by positivity,show 0<(r:ℝ)^8 by positivity]
  have tot (I : Finset (Fin k)) : mass c univ I = 2*∑ i ∈ I, e i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => m i
  let X := layer c h univ h
  have xs : X ⊆ univ := subset_univ _
  have xc := (card_le_card xs).trans V.le
  have sd' := (card_le_card xs).trans sd
  have log' := (mul_le_mul_of_nonneg_left (add_le_add_left (logCard_mono xs) 1)
    (Nat.cast_nonneg (α:=ℝ) (r^7))).trans logs
  have HX := H.sub xs (Subset.refl B)
  have KX := K.sub xs (Subset.refl D)
  apply Classical.byContradiction
  intro bad
  apply bad
  apply crossing HX (K := (show Caps c X D (r^5) (r^7) from
    ⟨sc,rp,H.sq,HX.all,fun i hi => (KX.small _ hi).trans (Nat.mul_le_mul_left _ ab)⟩))
    KX.small (by positivity) (t:=r^3) (by positivity) (by rw [← pow_add])
  · refine forceMany HX bad (1000*r^4) le_rfl (Nat.pow_le_pow_right pr (by decide)) ?_ ?_ sd'
      (log'.trans (by gcongr)) ?_
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ xc))
      simp only [mul_pow,← pow_mul,← pow_add];apply Nat.pow_le_pow_right pr; decide
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left xc 2))
      simp only [← pow_mul,← pow_add];apply Nat.pow_le_pow_right pr; decide
    · have lm := layer_mass (peel H hh) h
      rw [tot] at lm
      unfold X at *
      linarith only [lm,Nat.mul_le_mul_left (2*(1000*r^4)) xc,Nat.mul_le_mul_right (r^5) big,mb,
        Nat.zero_le (h^3*r^10),Nat.zero_le (fee*r^10),show 0<r^10 by positivity]
  refine forceMany KX bad (1000*r^3) ab (Nat.pow_le_pow_right pr (by decide)) ?_ ?_ sd' log' ?_
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ xc))
    exact le_of_eq (by ring)
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left xc 2))
    exact le_of_eq (by ring)
  · have lm := layer_mass (peel K hh) h
    rw [tot] at lm
    unfold X at *
    linarith only [lm,Nat.mul_le_mul_left (2*(1000*r^3)) xc,Nat.mul_le_mul_right (r^4) big,md,
      Nat.mul_le_mul_left (h^3) (Nat.pow_le_pow_right pr (show 8 ≤ 9 by decide)),
      Nat.zero_le (h^3*r^8),Nat.zero_le (fee*r^9),show 0<r^9 by positivity]
end Rainbow.Nested
