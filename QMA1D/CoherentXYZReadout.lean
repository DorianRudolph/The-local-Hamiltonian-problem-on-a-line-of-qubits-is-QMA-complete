import QMA1D.CoherentSamplerSelector
import QMA1D.XYZReadoutCircuitSemantics

/-! Emit coherent circuits for the selected signed XYZ terms. -/

namespace QMA1D

def coherentXYZSites {n w : ℕ} (data : Fin n → Fin w) (flag : Fin w) (hf : ∀ i, data i ≠ flag)
    (t : XYZPauliTerm n) : List (ControlledPauliSite flag) :=
  (xyzTermReadoutSites t).map fun (i,a) => ⟨a,data i,hf i⟩

def coherentXYZBranch {n w : ℕ} (data : Fin n → Fin w) (flag out : Fin w) (hfo : flag ≠ out)
    (hf : ∀ i, data i ≠ flag) (ho : ∀ i, data i ≠ out) (t : XYZPauliTerm n) (neg : Bool) :
    CoherentPauliBranch out :=
  ⟨flag,hfo,coherentXYZSites data flag hf t,fun s hs => by
    obtain ⟨⟨i,a⟩,_,rfl⟩ := List.mem_map.mp hs
    exact ho i,neg⟩

theorem coherentXYZBranch_length {n w : ℕ} (data : Fin n → Fin w) (flag out : Fin w) (hfo : flag ≠ out)
    (hf : ∀ i, data i ≠ flag) (ho : ∀ i, data i ≠ out) (t : XYZPauliTerm n) (neg : Bool) :
    (coherentXYZBranch data flag out hfo hf ho t neg).circuit.length ≤ 83 := by
  let R := coherentXYZBranch data flag out hfo hf ho t neg
  have hL : R.sites.length≤2 := by
    change (coherentXYZSites data flag hf t).length≤2
    simpa only [coherentXYZSites,List.length_map] using xyzTermReadoutSites_length t
  exact R.circuit_length.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 41 hL) 1)

theorem coherentXYZBranch_parity {n w : ℕ} (data : Fin n → Fin w) (flag out : Fin w) (hfo : flag ≠ out)
    (hf : ∀ i, data i ≠ flag) (ho : ∀ i, data i ≠ out) (t : XYZPauliTerm n) (neg : Bool)
    (z : Fin w → Bool) :
    let R := coherentXYZBranch data flag out hfo hf ho t neg
    let x : SpinConfig 2 n := fun i => ⟨(z (data i)).toNat,by cases z (data i) <;> decide⟩
    xor neg (pauliWordParity z R.sites) = pauliReadoutAccepts (xyzTermWord t) neg x := by
  intro R x
  rw [← xyzTermReadoutAccepts_exact]
  congr 1
  let f (s : Fin n × PauliAxis) : ControlledPauliSite flag := ⟨s.2,data s.1,hf s.1⟩
  have h (s : Fin n × PauliAxis) : decide ((x s.1).val=1)=z (data s.1) := by
    change decide ((z (data s.1)).toNat=1)=_
    cases z (data s.1) <;> rfl
  change pauliWordParity z ((xyzTermReadoutSites t).map f)=_
  unfold xyzTermReadoutParity
  induction xyzTermReadoutSites t with
  | nil => rfl
  | cons s ss ih => simp only [List.map_cons,pauliWordParity,List.foldr_cons,h,ih,f]

end QMA1D
