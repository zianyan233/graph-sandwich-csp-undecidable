module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Sandwich

structure FG where
  V : Type
  finite : Fintype V
  graph : SimpleGraph V

attribute [instance] FG.finite

def PD (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y⦄, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y

abbrev Emb (A B : FG) := A.graph ↪g B.graph

def Strong (A B : FG) (f : A.V → B.V) : Prop :=
  ∀ x y, A.graph.Adj x y ↔ B.graph.Adj (f x) (f y)

def liftClass (C : FG → Prop) (A : FG) : Prop :=
  ∃ (B : FG) (f : A.V → B.V), C B ∧ Strong A B f

def twin (G : SimpleGraph V) : Setoid V where
  r x y := ∀ z, G.Adj x z ↔ G.Adj y z
  iseqv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h k z => (h z).trans (k z)⟩

def sepGraph (G : SimpleGraph V) : SimpleGraph (Quotient (twin G)) where
  Adj := fun x y => Quotient.liftOn₂ x y G.Adj (by
    intro a b c d hac hbd
    apply propext
    exact (hac b).trans ((G.adj_comm _ _).trans ((hbd c).trans (G.adj_comm _ _))))
  symm := ⟨by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun h => G.adj_symm h⟩
  loopless := ⟨by intro x; induction x using Quotient.inductionOn; exact G.irrefl⟩

noncomputable def sep (A : FG) : FG := by
  classical
  exact ⟨Quotient (twin A.graph), Quotient.fintype (twin A.graph), sepGraph A.graph⟩

def q (A : FG) (a : A.V) : (sep A).V :=
  @Quotient.mk A.V (twin A.graph) a

theorem q_strong (A : FG) : Strong A (sep A) (q A) := fun _ _ => Iff.rfl

theorem sep_pd (G : SimpleGraph V) : PD (sepGraph G) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound (fun z => h (@Quotient.mk V (twin G) z))

theorem strong_injective {A B : FG} {f : A.V → B.V}
    (hf : Strong A B f) (hp : PD A.graph) : Function.Injective f := by
  intro x y h
  apply hp
  intro z
  rw [hf x z, hf y z, h]

def forbid (F : List FG) (G : FG) : Prop :=
  ∀ A ∈ F, ¬ Nonempty (Emb A G)

def compiled (F : List FG) (H : FG) : Prop :=
  PD H.graph ∧ ∃ A ∈ F, Nonempty (Emb A H) ∧
    Fintype.card H.V ≤ Fintype.card A.V + Fintype.card A.V * Fintype.card A.V

def freeCompiled (F : List FG) (G : FG) : Prop :=
  ∀ H, compiled F H → ¬ Nonempty (Emb H G)

theorem small_pd_extension {A B : FG} (hB : PD B.graph) (e : Emb A B) :
    ∃ H : FG, PD H.graph ∧ Nonempty (Emb A H) ∧ Nonempty (Emb H B) ∧
      Fintype.card H.V ≤ Fintype.card A.V + Fintype.card A.V * Fintype.card A.V := by
  classical
  have hasW (x y : A.V) (hne : x ≠ y) :
      ∃ z, ¬ (B.graph.Adj (e x) z ↔ B.graph.Adj (e y) z) := by
    by_contra! hn
    exact hne (e.injective (hB hn))
  let w (p : A.V × A.V) : B.V :=
    if h : p.1 = p.2 then e p.1 else Classical.choose (hasW p.1 p.2 h)
  let carrier : Finset B.V := Finset.univ.image e ∪ Finset.univ.image w
  let U : FG := ⟨{x // x ∈ carrier}, inferInstance, B.graph.comap Subtype.val⟩
  let i (x : A.V) : U.V := ⟨e x, Finset.mem_union_left _ (Finset.mem_image_of_mem e (Finset.mem_univ x))⟩
  let j (p : A.V × A.V) : U.V := ⟨w p, Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ p))⟩
  let k : A.V → (sep U).V := q U ∘ i
  have hk : Function.Injective k := by
    intro x y eq
    by_contra hne
    have no := Classical.choose_spec (hasW x y hne)
    have hw : (j (x,y)).val = Classical.choose (hasW x y hne) := by
      change w (x,y) = _
      simp [w, hne]
    have hh := (Quotient.exact eq : (twin U.graph).r (i x) (i y)) (j (x,y))
    change B.graph.Adj (e x) (j (x,y)).val ↔ B.graph.Adj (e y) (j (x,y)).val at hh
    rw [hw] at hh
    exact no hh
  let R : (sep U).V → U.V := fun v => Classical.choose (Quotient.mk_surjective v)
  have hR (v : (sep U).V) : q U (R v) = v := Classical.choose_spec (Quotient.mk_surjective v)
  have hinj : Function.Injective R := by
    intro x y h
    rw [← hR x, ← hR y, h]
  refine ⟨sep U, sep_pd U.graph, ⟨⟨⟨k, hk⟩, ?_⟩⟩,
    ⟨⟨⟨Subtype.val ∘ R, Subtype.val_injective.comp hinj⟩, ?_⟩⟩, ?_⟩
  · exact e.map_rel_iff
  · intro x y
    change U.graph.Adj (R x) (R y) ↔ (sep U).graph.Adj x y
    rw [q_strong U, hR, hR]
  · calc
      Fintype.card (sep U).V ≤ Fintype.card U.V := Fintype.card_le_of_injective R hinj
      _ = carrier.card := Fintype.card_coe carrier
      _ ≤ (Finset.univ.image e).card + (Finset.univ.image w).card := Finset.card_union_le _ _
      _ ≤ Fintype.card A.V + Fintype.card A.V * Fintype.card A.V := by
        simpa only [Finset.card_univ, Fintype.card_prod] using
          (Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := e))
            (Finset.card_image_le (s := Finset.univ) (f := w)))

theorem compiler_correct (F : List FG) (G : FG) :
    freeCompiled F G ↔ liftClass (forbid F) G := by
  constructor
  · intro h
    let r : (sep G).V → G.V := fun v => Classical.choose (Quotient.mk_surjective v)
    have hr : Function.RightInverse r (q G) := fun v => Classical.choose_spec (Quotient.mk_surjective v)
    let repr : Emb (sep G) G := ⟨⟨r, hr.injective⟩, by
      intro x y
      change G.graph.Adj (r x) (r y) ↔ _
      rw [q_strong G, hr x, hr y]⟩
    refine ⟨sep G, q G, ?_, q_strong G⟩
    intro A hA ⟨e⟩
    obtain ⟨H, hp, hAH, ⟨hHB⟩, hs⟩ := small_pd_extension (sep_pd G.graph) e
    exact h H ⟨hp, A, hA, hAH, hs⟩ ⟨hHB.trans repr⟩
  · rintro ⟨B, f, hB, hf⟩ H ⟨hp, A, hA, ⟨a⟩, _⟩ ⟨e⟩
    have hm : Strong H B (f ∘ e) := fun x y => e.map_rel_iff.symm.trans (hf (e x) (e y))
    let b : Emb H B := ⟨⟨f ∘ e, strong_injective hm hp⟩, by intro x y; exact (hm x y).symm⟩
    exact hB A hA ⟨a.trans b⟩

def JEP (C : FG → Prop) : Prop :=
  ∀ A B : FG, C A → C B → ∃ H : FG, C H ∧ Nonempty (Emb A H) ∧ Nonempty (Emb B H)

theorem jep_lifts {C : FG → Prop} (h : JEP C) : JEP (liftClass C) := by
  rintro A B ⟨A', f, hA, hf⟩ ⟨B', g, hB, hg⟩
  obtain ⟨K, hK, ⟨u⟩, ⟨v⟩⟩ := h A' B' hA hB
  let k : A.V ⊕ B.V → K.V := Sum.elim (u ∘ f) (v ∘ g)
  let H : FG := ⟨A.V ⊕ B.V, inferInstance, K.graph.comap k⟩
  refine ⟨H, ⟨K, k, hK, fun _ _ => Iff.rfl⟩, ⟨⟨⟨Sum.inl, Sum.inl_injective⟩, ?_⟩⟩,
    ⟨⟨⟨Sum.inr, Sum.inr_injective⟩, ?_⟩⟩⟩
  · intro x y
    exact u.map_rel_iff.trans (hf x y).symm
  · intro x y
    exact v.map_rel_iff.trans (hg x y).symm

def CofinalPD (C : FG → Prop) : Prop :=
  ∀ A : FG, C A → ∃ B : FG, C B ∧ PD B.graph ∧ Nonempty (Emb A B)

theorem jep_reflects {C : FG → Prop} (cof : CofinalPD C)
    (h : JEP (liftClass C)) : JEP C := by
  intro A B hA hB
  obtain ⟨P, hP, hp, ⟨i⟩⟩ := cof A hA
  obtain ⟨Q, hQ, hq, ⟨j⟩⟩ := cof B hB
  obtain ⟨H, ⟨K, f, hK, hf⟩, ⟨u⟩, ⟨v⟩⟩ :=
    h P Q ⟨P, id, hP, fun _ _ => Iff.rfl⟩ ⟨Q, id, hQ, fun _ _ => Iff.rfl⟩
  have hu : Strong P K (f ∘ u) := fun x y => u.map_rel_iff.symm.trans (hf (u x) (u y))
  have hv : Strong Q K (f ∘ v) := fun x y => v.map_rel_iff.symm.trans (hf (v x) (v y))
  let a : Emb P K := ⟨⟨f ∘ u, strong_injective hu hp⟩, by intro x y; exact (hu x y).symm⟩
  let b : Emb Q K := ⟨⟨f ∘ v, strong_injective hv hq⟩, by intro x y; exact (hv x y).symm⟩
  exact ⟨K, hK, ⟨i.trans a⟩, ⟨j.trans b⟩⟩

theorem transfer (F : List FG) (cof : CofinalPD (forbid F)) :
    JEP (freeCompiled F) ↔ JEP (forbid F) := by
  have e : freeCompiled F = liftClass (forbid F) := funext fun G => propext (compiler_correct F G)
  rw [e]
  exact ⟨jep_reflects cof, jep_lifts⟩

theorem pd_of_private_blocks (G : SimpleGraph V) (block : V → ι) (rim : V → Prop)
    (neighbor : ∀ x, ∃ z, rim z ∧ block x = block z ∧ G.Adj x z)
    (privateEdge : ∀ x z, rim z → G.Adj x z → block x = block z)
    (within : ∀ x y, block x = block y →
      (∀ z, block x = block z → (G.Adj x z ↔ G.Adj y z)) → x = y) :
    PD G := by
  intro x y twins
  obtain ⟨z, hz, hb, ha⟩ := neighbor x
  exact within x y (hb.trans (privateEdge y z hz ((twins z).mp ha)).symm) (fun z _ => twins z)

/-- Abstract triangle check for the guarded coloured joint embedding. -/
theorem no_new_triangles (old new : SimpleGraph V) (side : V → Bool)
    (within : ∀ x y, old.Adj x y → side x = side y)
    (cross : ∀ x y, new.Adj x y → ¬ old.Adj x y → side x ≠ side y)
    (wedge : ∀ x y z, new.Adj x y → ¬ old.Adj x y →
      new.Adj x z → ¬ old.Adj x z → ¬ old.Adj y z) :
    ∀ x y z, new.Adj x y → new.Adj y z → new.Adj z x → old.Adj x y := by
  intro x y z hxy hyz hzx
  by_contra hxy'
  have hs := cross x y hxy hxy'
  have hshape : old.Adj x z ∨ old.Adj y z := by
    by_contra! h
    have a := cross x z (new.adj_symm hzx) h.1
    have b := cross y z hyz h.2
    cases ex : side x <;> cases ey : side y <;> cases ez : side z <;> simp_all
  rcases hshape with hxz | hyz'
  · have hyz' : ¬ old.Adj y z := fun h => hs ((within x z hxz).trans (within y z h).symm)
    exact wedge y x z (new.adj_symm hxy) (fun h => hxy' (old.adj_symm h)) hyz hyz' hxz
  · have hxz : ¬ old.Adj x z := fun h => hs ((within x z h).trans (within y z hyz').symm)
    exact wedge x y z hxy hxy' (new.adj_symm hzx) hxz hyz'

theorem same_type_guard_wedge (old new : SimpleGraph V)
    (grid : V → Prop) (tile : V → Option ℕ) (selected : V → ℕ)
    (disjoint : ∀ x, grid x → tile x = none)
    (gridGuard : ∀ x y, grid x → grid y → ¬ old.Adj x y)
    (tileGuard : ∀ x y i, tile x = some i → tile y = some i → ¬ old.Adj x y)
    (added : ∀ x y, new.Adj x y → ¬ old.Adj x y →
      (grid x ∧ tile y = some (selected x)) ∨ (grid y ∧ tile x = some (selected y))) :
    ∀ x y z, new.Adj x y → ¬ old.Adj x y →
      new.Adj x z → ¬ old.Adj x z → ¬ old.Adj y z := by
  intro x y z xy nxy xz nxz
  rcases added x y xy nxy with ⟨gx, ty⟩ | ⟨gy, tx⟩ <;>
    rcases added x z xz nxz with ⟨gx', tz⟩ | ⟨gz, tx'⟩
  · exact tileGuard y z (selected x) ty tz
  · simp [disjoint x gx] at tx'
  · simp [disjoint x gx'] at tx
  · exact gridGuard y z gy gz

end Sandwich
