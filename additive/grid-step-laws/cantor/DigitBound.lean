import Mathlib
namespace DigitBound
open Finset

set_option maxHeartbeats 5000000 in
def Cantor (x : ℝ) : Prop := ∃ f : ℕ → ℝ, f 0 = x ∧ ∀ n, 0 ≤ f n ∧ f n ≤ 1/3 ∧
    (f (n+1) = 4*f n ∨ f (n+1) = 4*f n-1)

set_option maxHeartbeats 5000000 in
def Pair (x y : ℝ) : Prop := Cantor x ∧ Cantor y ∧ Cantor ((3*x+y)/4) ∧ Cantor ((x+3*y)/4)

set_option maxHeartbeats 5000000 in
theorem bounds {x : ℝ} (h : Cantor x) : 0 ≤ x ∧ x ≤ 1/3 := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨(hf 0).1,(hf 0).2.1⟩

set_option maxHeartbeats 5000000 in
theorem children {x : ℝ} (h : Cantor x) : Cantor (4*x) ∨ Cantor (4*x-1) := by
  obtain ⟨f,rfl,hf⟩ := h
  have next : Cantor (f 1) := ⟨fun n => f (n+1), rfl, fun n => hf (n+1)⟩
  rcases (hf 0).2.2 with h|h
  · left
    rwa [← h]
  · right
    rwa [← h]

set_option maxHeartbeats 5000000 in
theorem split {x : ℝ} (h : Cantor x) : x ≤ 1/12 ∨ 1/4 ≤ x := by
  rcases children h with h|h
  · left
    linarith [(bounds h).2]
  · right
    linarith [(bounds h).1]

set_option maxHeartbeats 5000000 in
theorem extremal {x y : ℝ} (p : Pair x y) (hx : x ≤ 1/12) (hy : 1/4 ≤ y) :
    x = 0 ∧ y = 1/3 := by
  obtain ⟨lx,ux⟩ := bounds p.1
  obtain ⟨ly,uy⟩ := bounds p.2.1
  have a : (3*x+y)/4 ≤ 1/12 := by
    rcases split p.2.2.1 with h|h
    · exact h
    · linarith
  have b : 1/4 ≤ (x+3*y)/4 := by
    rcases split p.2.2.2 with h|h
    · linarith
    · exact h
  constructor <;> linarith

set_option maxHeartbeats 5000000 in
theorem rescale {x y e : ℝ} (p : Pair x y) (h : x < y)
    (branch : (e = 0 ∧ y ≤ 1/12) ∨ (e = 1 ∧ 1/4 ≤ x)) :
    Pair (4*x-e) (4*y-e) := by
  have keep (w : ℝ) (c : Cantor w) (lo : x ≤ w) (hi : w ≤ y) : Cantor (4*w-e) := by
    rcases branch with ⟨rfl,u⟩ | ⟨rfl,v⟩
    · rw [sub_zero]
      rcases children c with hc|hc
      · exact hc
      · linarith [(bounds hc).1]
    · rcases children c with hc|hc
      · linarith [(bounds hc).2]
      · exact hc
  refine ⟨keep x p.1 le_rfl h.le, keep y p.2.1 h.le le_rfl, ?_, ?_⟩
  · rw [show (3*(4*x-e)+(4*y-e))/4 = 4*((3*x+y)/4)-e by ring]
    exact keep _ p.2.2.1 (by linarith) (by linarith)
  · rw [show (4*x-e+3*(4*y-e))/4 = 4*((x+3*y)/4)-e by ring]
    exact keep _ p.2.2.2 (by linarith) (by linarith)

set_option maxHeartbeats 5000000 in
theorem narrow (n : ℕ) (x y z : ℝ) (hxy : x < y) (hyz : y < z)
    (p : Pair x y) (q : Pair y z) (r : Pair x z) : 4^n * (z-x) ≤ 1/3 := by
  induction n generalizing x y z with
  | zero =>
    rw [pow_zero, one_mul]
    linarith [(bounds p.1).1,(bounds q.2.1).2]
  | succ n ih =>
    have same : z ≤ 1/12 ∨ 1/4 ≤ x := by
      rcases split q.2.1 with hz|hz
      · exact Or.inl hz
      rcases split p.1 with hx|hx
      · obtain ⟨x0,z1⟩ := extremal r hx hz
        rcases split p.2.1 with hy|hy
        · linarith [(extremal q hy hz).1]
        · linarith [(extremal p hx hy).2]
      exact Or.inr hx
    obtain ⟨e,hb⟩ : ∃ e : ℝ, (e = 0 ∧ z ≤ 1/12) ∨ (e = 1 ∧ 1/4 ≤ x) := by
      rcases same with s|s
      · exact ⟨0,Or.inl ⟨rfl,s⟩⟩
      · exact ⟨1,Or.inr ⟨rfl,s⟩⟩
    have a : Pair (4*x-e) (4*y-e) := by
      apply rescale p hxy
      rcases hb with ⟨u,v⟩|h
      · exact Or.inl ⟨u, by linarith⟩
      · exact Or.inr h
    have b : Pair (4*y-e) (4*z-e) := by
      apply rescale q hyz
      rcases hb with h|⟨u,v⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, by linarith⟩
    have c := rescale r (lt_trans hxy hyz) hb
    rw [show 4^(n+1)*(z-x)=4^n*((4*z-e)-(4*x-e)) by ring]
    exact ih _ _ _ (by linarith) (by linarith) a b c

set_option maxHeartbeats 5000000 in
theorem no_three (x y z : ℝ) (hxy : x < y) (hyz : y < z)
    (p : Pair x y) (q : Pair y z) (r : Pair x z) : False := by
  have h : 0 < z-x := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/3:ℝ)/(z-x)) (show (1:ℝ) < 4 by norm_num)
  exact (not_lt_of_ge (narrow n x y z hxy hyz p q r)) ((div_lt_iff₀ h).mp hn)

set_option maxHeartbeats 5000000 in
theorem sum_obstruction (x y z t : ℝ) (hxy : x < y) (hyz : y < z)
    (h : ∀ a ∈ ({x,y,z} : Set ℝ), ∀ b ∈ ({x,y,z} : Set ℝ), Cantor (t+a+3*b)) : False := by
  have pairwise (a b : ℝ) (ha : a ∈ ({x,y,z} : Set ℝ)) (hb : b ∈ ({x,y,z} : Set ℝ)) :
      Pair (t+4*a) (t+4*b) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [show t+4*a = t+a+3*a by ring]
      exact h a ha a ha
    · rw [show t+4*b = t+b+3*b by ring]
      exact h b hb b hb
    · rw [show (3*(t+4*a)+(t+4*b))/4=t+b+3*a by ring]
      exact h b hb a ha
    · rw [show (t+4*a+3*(t+4*b))/4=t+a+3*b by ring]
      exact h a ha b hb
  exact no_three (t+4*x) (t+4*y) (t+4*z) (by linarith) (by linarith)
    (pairwise x y (by simp) (by simp)) (pairwise y z (by simp) (by simp))
    (pairwise x z (by simp) (by simp))

end DigitBound
