// SPDX-License-Identifier: BSD-3-Clause
// Compiler-synthesized, Z3-proof-authorized multi-cycle macro-stepping pass.

constexpr llvm::StringLiteral behavioralMacroStepSupport = R"cpp(
namespace pyc_behavior {

inline constexpr std::uint64_t kMacroInfHorizon = std::uint64_t{1} << 60;

template <unsigned W, class Enable = void> struct MacroVal;

template <> struct MacroVal<1, void> {
  bool v0 = false;
  std::uint64_t kZero = 0;
  std::uint64_t kOne = 0;

  std::uint64_t horizon() const noexcept { return v0 ? kOne : kZero; }
  std::int64_t slope() const noexcept { return 0; }
  Bits<1> bits0() const noexcept { return Bits<1>{v0}; }
  FourState<1> toKnownFourState() const noexcept {
    return FourState<1>::known(Bits<1>{v0});
  }

  static MacroVal constant(bool b) noexcept {
    return b ? MacroVal{true, 0, kMacroInfHorizon}
             : MacroVal{false, kMacroInfHorizon, 0};
  }
  static MacroVal fromBits(const Bits<1> &b,
                           std::uint64_t h = kMacroInfHorizon) noexcept {
    return b.toBool() ? MacroVal{true, 0, h} : MacroVal{false, h, 0};
  }

  bool operator==(const MacroVal &o) const noexcept {
    return v0 == o.v0 && kZero == o.kZero && kOne == o.kOne;
  }
  bool operator!=(const MacroVal &o) const noexcept { return !(*this == o); }
};

template <unsigned W>
struct MacroVal<W, std::enable_if_t<(W > 1 && W <= 64)>> {
  static constexpr std::uint64_t kMask =
      W == 64 ? ~std::uint64_t{0} : ((std::uint64_t{1} << W) - 1);

  std::uint64_t v0 = 0;
  std::int64_t delta = 0;
  std::uint64_t h = 0;

  std::uint64_t horizon() const noexcept { return h; }
  std::int64_t slope() const noexcept { return delta; }
  Bits<W> bits0() const noexcept { return Bits<W>{v0 & kMask}; }
  FourState<W> toKnownFourState() const noexcept {
    return FourState<W>::known(Bits<W>{v0 & kMask});
  }

  static MacroVal constant(std::uint64_t c) noexcept {
    return MacroVal{c & kMask, 0, kMacroInfHorizon};
  }
  static MacroVal fromBits(const Bits<W> &b,
                           std::uint64_t hIn = kMacroInfHorizon) noexcept {
    return MacroVal{b.value() & kMask, 0, hIn};
  }

  void clampHorizon(std::uint64_t cap) noexcept {
    h = std::min(h, cap);
    if (h <= 1)
      delta = 0;
  }

  bool operator==(const MacroVal &o) const noexcept {
    return v0 == o.v0 && delta == o.delta && h == o.h;
  }
  bool operator!=(const MacroVal &o) const noexcept { return !(*this == o); }
};

template <unsigned W>
struct MacroVal<W, std::enable_if_t<(W > 64)>> {
  Bits<W> v0{};
  Bits<W> steadyMask{};
  std::uint64_t steadyH = 0;

  std::uint64_t horizon() const noexcept {
    if (steadyH == 0)
      return 0;
    return (steadyMask == Bits<W>::ones()) ? steadyH : std::uint64_t{1};
  }
  std::int64_t slope() const noexcept { return 0; }
  const Bits<W> &bits0() const noexcept { return v0; }
  FourState<W> toKnownFourState() const noexcept {
    return FourState<W>::known(v0);
  }

  static MacroVal fromBits(const Bits<W> &b,
                           std::uint64_t hIn = kMacroInfHorizon) noexcept {
    if (hIn == 0)
      return MacroVal{b, Bits<W>{}, 0};
    if (hIn == 1)
      return MacroVal{b, Bits<W>{}, 1};
    return MacroVal{b, Bits<W>::ones(), hIn};
  }

  void clampHorizon(std::uint64_t cap) noexcept {
    steadyH = std::min(steadyH, cap);
    if (steadyH <= 1)
      steadyMask = Bits<W>{};
  }

  bool operator==(const MacroVal &o) const noexcept {
    return v0 == o.v0 && steadyMask == o.steadyMask && steadyH == o.steadyH;
  }
  bool operator!=(const MacroVal &o) const noexcept { return !(*this == o); }
};

inline std::uint64_t macroNoWrapSteps(std::uint64_t val, std::uint64_t maxVal,
                                      __int128 d128,
                                      std::uint64_t hIn) noexcept {
  if (hIn <= 1 || d128 == 0)
    return hIn;
  if (d128 > 0) {
    unsigned __int128 step = static_cast<unsigned __int128>(d128);
    if (step > maxVal - val)
      return 1;
    unsigned __int128 tmax = 1 + static_cast<unsigned __int128>(maxVal - val) / step;
    std::uint64_t cap = tmax > kMacroInfHorizon
                            ? kMacroInfHorizon
                            : static_cast<std::uint64_t>(tmax);
    return std::min(hIn, cap);
  } else {
    unsigned __int128 mag = static_cast<unsigned __int128>(-d128);
    if (mag > val)
      return 1;
    unsigned __int128 tmax = 1 + static_cast<unsigned __int128>(val) / mag;
    std::uint64_t cap = tmax > kMacroInfHorizon
                            ? kMacroInfHorizon
                            : static_cast<std::uint64_t>(tmax);
    return std::min(hIn, cap);
  }
}

template <unsigned W>
std::enable_if_t<(W > 1 && W <= 64), MacroVal<W>>
macroClampNoWrap(std::uint64_t v0, __int128 d128, std::uint64_t hIn) noexcept {
  constexpr std::uint64_t kMask = MacroVal<W>::kMask;
  v0 &= kMask;
  if (hIn == 0)
    return MacroVal<W>{v0, 0, 0};
  if (d128 == 0 || hIn == 1)
    return MacroVal<W>{v0, 0, hIn};
  std::uint64_t h = macroNoWrapSteps(v0, kMask, d128, hIn);
  if (h <= 1)
    return MacroVal<W>{v0, 0, h};
  if (d128 < static_cast<__int128>(std::numeric_limits<std::int64_t>::min()) ||
      d128 > static_cast<__int128>(std::numeric_limits<std::int64_t>::max()))
    return MacroVal<W>{v0, 0, 1};
  return MacroVal<W>{v0, static_cast<std::int64_t>(d128), h};
}

template <unsigned W>
std::int64_t macroSignedModularDelta(std::uint64_t v0,
                                     std::uint64_t v1) noexcept {
  if constexpr (W == 64) {
    return static_cast<std::int64_t>(v1 - v0);
  } else {
    constexpr std::uint64_t mod = std::uint64_t{1} << W;
    constexpr std::uint64_t half = mod >> 1;
    std::uint64_t diff = (v1 - v0) & (mod - 1);
    if (diff == 0)
      return 0;
    if (diff >= half)
      return -static_cast<std::int64_t>(mod - diff);
    return static_cast<std::int64_t>(diff);
  }
}

inline MacroVal<1> macroNot(const MacroVal<1> &a) noexcept {
  return MacroVal<1>{!a.v0, a.kOne, a.kZero};
}

inline MacroVal<1> macroAnd(const MacroVal<1> &a,
                            const MacroVal<1> &b) noexcept {
  return MacroVal<1>{a.v0 && b.v0, std::max(a.kZero, b.kZero),
                     std::min(a.kOne, b.kOne)};
}

inline MacroVal<1> macroOr(const MacroVal<1> &a,
                           const MacroVal<1> &b) noexcept {
  return MacroVal<1>{a.v0 || b.v0, std::min(a.kZero, b.kZero),
                     std::max(a.kOne, b.kOne)};
}

inline MacroVal<1> macroXor(const MacroVal<1> &a,
                            const MacroVal<1> &b) noexcept {
  bool v = (a.v0 != b.v0);
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  return v ? MacroVal<1>{true, 0, h} : MacroVal<1>{false, h, 0};
}

template <unsigned W>
MacroVal<W> macroBitNot(const MacroVal<W> &a) noexcept {
  if constexpr (W == 1) {
    return macroNot(a);
  } else if constexpr (W <= 64) {
    if (a.delta == 0)
      return MacroVal<W>{(~a.v0) & MacroVal<W>::kMask, 0, a.h};
    // ~x == (2^W - 1) - x in [0, 2^W - 1], exact affine negation!
    return macroClampNoWrap<W>((~a.v0) & MacroVal<W>::kMask,
                               -static_cast<__int128>(a.delta), a.h);
  } else {
    return MacroVal<W>{gfsim::bit_not(a.toKnownFourState()).value(),
                       a.steadyMask, a.steadyH};
  }
}

template <unsigned W>
MacroVal<W> macroBitAnd(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  if constexpr (W == 1) {
    return macroAnd(a, b);
  } else if constexpr (W <= 64) {
    if (a.h > 0 && a.v0 == 0 && a.delta == 0)
      return MacroVal<W>{0, 0, a.h};
    if (b.h > 0 && b.v0 == 0 && b.delta == 0)
      return MacroVal<W>{0, 0, b.h};
    if (a.h > 0 && a.v0 == MacroVal<W>::kMask && a.delta == 0)
      return MacroVal<W>{b.v0, std::min(a.h, b.h) > 1 ? b.delta : 0,
                         std::min(a.h, b.h)};
    if (b.h > 0 && b.v0 == MacroVal<W>::kMask && b.delta == 0)
      return MacroVal<W>{a.v0, std::min(a.h, b.h) > 1 ? a.delta : 0,
                         std::min(a.h, b.h)};
    std::uint64_t h = std::min(a.h, b.h);
    if (a.delta != 0 || b.delta != 0)
      h = std::min<std::uint64_t>(h, 1);
    return MacroVal<W>{(a.v0 & b.v0) & MacroVal<W>::kMask, 0, h};
  } else {
    if (a.v0 == Bits<W>{} && a.horizon() > 0)
      return MacroVal<W>::fromBits(a.v0, a.horizon());
    if (b.v0 == Bits<W>{} && b.horizon() > 0)
      return MacroVal<W>::fromBits(b.v0, b.horizon());
    return MacroVal<W>::fromBits(
        gfsim::bit_and(a.toKnownFourState(), b.toKnownFourState()).value(),
        std::min(a.horizon(), b.horizon()));
  }
}

template <unsigned W>
MacroVal<W> macroBitOr(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  if constexpr (W == 1) {
    return macroOr(a, b);
  } else if constexpr (W <= 64) {
    if (a.h > 0 && a.v0 == MacroVal<W>::kMask && a.delta == 0)
      return MacroVal<W>{MacroVal<W>::kMask, 0, a.h};
    if (b.h > 0 && b.v0 == MacroVal<W>::kMask && b.delta == 0)
      return MacroVal<W>{MacroVal<W>::kMask, 0, b.h};
    if (a.h > 0 && a.v0 == 0 && a.delta == 0)
      return MacroVal<W>{b.v0, std::min(a.h, b.h) > 1 ? b.delta : 0,
                         std::min(a.h, b.h)};
    if (b.h > 0 && b.v0 == 0 && b.delta == 0)
      return MacroVal<W>{a.v0, std::min(a.h, b.h) > 1 ? a.delta : 0,
                         std::min(a.h, b.h)};
    std::uint64_t h = std::min(a.h, b.h);
    if (a.delta != 0 || b.delta != 0)
      h = std::min<std::uint64_t>(h, 1);
    return MacroVal<W>{(a.v0 | b.v0) & MacroVal<W>::kMask, 0, h};
  } else {
    return MacroVal<W>::fromBits(
        gfsim::bit_or(a.toKnownFourState(), b.toKnownFourState()).value(),
        std::min(a.horizon(), b.horizon()));
  }
}

template <unsigned W>
MacroVal<W> macroBitXor(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  if constexpr (W == 1) {
    return macroXor(a, b);
  } else if constexpr (W <= 64) {
    std::uint64_t h = std::min(a.h, b.h);
    if (a.delta != 0 || b.delta != 0)
      h = std::min<std::uint64_t>(h, 1);
    return MacroVal<W>{(a.v0 ^ b.v0) & MacroVal<W>::kMask, 0, h};
  } else {
    return MacroVal<W>::fromBits(
        gfsim::bit_xor(a.toKnownFourState(), b.toKnownFourState()).value(),
        std::min(a.horizon(), b.horizon()));
  }
}

template <unsigned W>
MacroVal<W> macroAdd(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  if constexpr (W == 1) {
    return macroXor(a, b);
  } else if constexpr (W <= 64) {
    return macroClampNoWrap<W>(
        (a.v0 + b.v0) & MacroVal<W>::kMask,
        static_cast<__int128>(a.delta) + static_cast<__int128>(b.delta),
        std::min(a.h, b.h));
  } else {
    return MacroVal<W>::fromBits(
        gfsim::add(a.toKnownFourState(), b.toKnownFourState()).value(),
        std::min(a.horizon(), b.horizon()));
  }
}

template <unsigned W>
MacroVal<W> macroSub(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  if constexpr (W == 1) {
    return macroXor(a, b);
  } else if constexpr (W <= 64) {
    return macroClampNoWrap<W>(
        (a.v0 - b.v0) & MacroVal<W>::kMask,
        static_cast<__int128>(a.delta) - static_cast<__int128>(b.delta),
        std::min(a.h, b.h));
  } else {
    return MacroVal<W>::fromBits(
        gfsim::sub(a.toKnownFourState(), b.toKnownFourState()).value(),
        std::min(a.horizon(), b.horizon()));
  }
}

template <unsigned W>
MacroVal<W> macroMul(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  if constexpr (W == 1) {
    return macroAnd(a, b);
  } else if constexpr (W <= 64) {
    std::uint64_t h = std::min(a.h, b.h);
    std::uint64_t v0 = (a.v0 * b.v0) & MacroVal<W>::kMask;
    if (a.delta == 0 && b.delta == 0)
      return MacroVal<W>{v0, 0, h};
    if (a.delta == 0)
      return macroClampNoWrap<W>(
          v0, static_cast<__int128>(a.v0) * static_cast<__int128>(b.delta), h);
    if (b.delta == 0)
      return macroClampNoWrap<W>(
          v0, static_cast<__int128>(b.v0) * static_cast<__int128>(a.delta), h);
    return MacroVal<W>{v0, 0, std::min<std::uint64_t>(h, 1)};
  } else {
    return MacroVal<W>::fromBits(
        gfsim::mul(a.toKnownFourState(), b.toKnownFourState()).value(),
        std::min(a.horizon(), b.horizon()));
  }
}

template <unsigned W>
MacroVal<W> macroShl(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  if constexpr (W == 1) {
    bool v = a.v0 && !b.v0;
    if (b.v0)
      return MacroVal<1>{false, b.kOne, 0};
    return MacroVal<1>::fromBits(Bits<1>{v}, h);
  } else if constexpr (W <= 64) {
    std::uint64_t sh = b.v0;
    std::uint64_t v0 = (sh < W ? (a.v0 << sh) : 0) & MacroVal<W>::kMask;
    if (b.delta != 0)
      return MacroVal<W>{v0, 0, std::min<std::uint64_t>(h, 1)};
    if (sh >= W)
      return MacroVal<W>{0, 0, b.h};
    if (a.delta == 0)
      return MacroVal<W>{v0, 0, h};
    return macroClampNoWrap<W>(v0, static_cast<__int128>(a.delta) << sh, h);
  } else {
    return MacroVal<W>::fromBits(
        gfsim::shl(a.toKnownFourState(), b.toKnownFourState()).value(), h);
  }
}

template <unsigned W>
MacroVal<W> macroLshr(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  if constexpr (W == 1) {
    bool v = a.v0 && !b.v0;
    if (b.v0)
      return MacroVal<1>{false, b.kOne, 0};
    return MacroVal<1>::fromBits(Bits<1>{v}, h);
  } else if constexpr (W <= 64) {
    std::uint64_t sh = b.v0;
    std::uint64_t v0 = (sh < W ? (a.v0 >> sh) : 0) & MacroVal<W>::kMask;
    if (b.delta != 0)
      return MacroVal<W>{v0, 0, std::min<std::uint64_t>(h, 1)};
    if (sh >= W)
      return MacroVal<W>{0, 0, b.h};
    if (a.delta == 0)
      return MacroVal<W>{v0, 0, h};
    return MacroVal<W>{v0, 0, std::min<std::uint64_t>(h, 1)};
  } else {
    return MacroVal<W>::fromBits(
        gfsim::lshr(a.toKnownFourState(), b.toKnownFourState()).value(), h);
  }
}

template <unsigned W>
MacroVal<W> macroAshr(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  auto res = gfsim::ashr(a.toKnownFourState(), b.toKnownFourState()).value();
  if (a.slope() != 0 || b.slope() != 0)
    h = std::min<std::uint64_t>(h, 1);
  return MacroVal<W>::fromBits(res, h);
}

template <unsigned W>
MacroVal<W> macroUdiv(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  auto r = gfsim::udiv(a.toKnownFourState(), b.toKnownFourState());
  if (!r.isFullyKnown())
    return MacroVal<W>::fromBits(Bits<W>{}, 0);
  if (a.slope() != 0 || b.slope() != 0)
    h = std::min<std::uint64_t>(h, 1);
  return MacroVal<W>::fromBits(r.value(), h);
}

template <unsigned W>
MacroVal<W> macroUrem(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  auto r = gfsim::urem(a.toKnownFourState(), b.toKnownFourState());
  if (!r.isFullyKnown())
    return MacroVal<W>::fromBits(Bits<W>{}, 0);
  if (a.slope() != 0 || b.slope() != 0)
    h = std::min<std::uint64_t>(h, 1);
  return MacroVal<W>::fromBits(r.value(), h);
}

template <unsigned W>
MacroVal<W> macroSdiv(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  auto r = gfsim::sdiv(a.toKnownFourState(), b.toKnownFourState());
  if (!r.isFullyKnown())
    return MacroVal<W>::fromBits(Bits<W>{}, 0);
  if (a.slope() != 0 || b.slope() != 0)
    h = std::min<std::uint64_t>(h, 1);
  return MacroVal<W>::fromBits(r.value(), h);
}

template <unsigned W>
MacroVal<W> macroSrem(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t h = std::min(a.horizon(), b.horizon());
  auto r = gfsim::srem(a.toKnownFourState(), b.toKnownFourState());
  if (!r.isFullyKnown())
    return MacroVal<W>::fromBits(Bits<W>{}, 0);
  if (a.slope() != 0 || b.slope() != 0)
    h = std::min<std::uint64_t>(h, 1);
  return MacroVal<W>::fromBits(r.value(), h);
}

template <unsigned Out, unsigned In>
MacroVal<Out> macroZeroExtend(const MacroVal<In> &in) noexcept {
  if constexpr (Out == In) {
    return in;
  } else if constexpr (Out <= 64 && In == 1) {
    return MacroVal<Out>{in.v0 ? 1ULL : 0ULL, 0, in.horizon()};
  } else if constexpr (Out <= 64 && In <= 64) {
    // Non-wrapping trajectory in [0, 2^In - 1] automatically stays non-wrapping
    // in [0, 2^Out - 1] with the exact same (v0, delta, h)!
    return MacroVal<Out>{in.v0, in.h > 1 ? in.delta : 0, in.h};
  } else {
    std::uint64_t h = in.slope() != 0
                          ? std::min<std::uint64_t>(in.horizon(), 1)
                          : in.horizon();
    return MacroVal<Out>::fromBits(
        gfsim::zero_extend<Out>(in.toKnownFourState()).value(), h);
  }
}

template <unsigned Out, unsigned In>
MacroVal<Out> macroSignExtend(const MacroVal<In> &in) noexcept {
  if constexpr (Out == In) {
    return in;
  } else {
    std::uint64_t h = in.slope() != 0
                          ? std::min<std::uint64_t>(in.horizon(), 1)
                          : in.horizon();
    return MacroVal<Out>::fromBits(
        gfsim::sign_extend<Out>(in.toKnownFourState()).value(), h);
  }
}

template <unsigned Out, unsigned In>
MacroVal<Out> macroSlice(const MacroVal<In> &in, unsigned low) noexcept {
  if constexpr (In == 1) {
    return in;
  } else if constexpr (In > 64) {
    const auto valSlice = sliceWords<Out, In>(in.v0, low);
    if (in.steadyH == 0)
      return MacroVal<Out>::fromBits(valSlice, 0);
    const auto maskSlice = sliceWords<Out, In>(in.steadyMask, low);
    if constexpr (Out <= 64) {
      return MacroVal<Out>::fromBits(
          valSlice, (maskSlice == Bits<Out>::ones()) ? in.steadyH
                                                     : std::uint64_t{1});
    } else {
      if (maskSlice == Bits<Out>{} || in.steadyH <= 1)
        return MacroVal<Out>{valSlice, Bits<Out>{}, 1};
      return MacroVal<Out>{valSlice, maskSlice, in.steadyH};
    }
  } else {
    constexpr std::uint64_t outMask =
        Out == 64 ? ~std::uint64_t{0} : ((std::uint64_t{1} << Out) - 1);
    std::uint64_t vMid = (low < 64 ? (in.v0 >> low) : 0) & outMask;
    if (in.delta == 0 || in.h <= 1)
      return MacroVal<Out>::fromBits(Bits<Out>{vMid}, in.h);
    bool divisible =
        (low == 0) ||
        (low < 63 && (in.delta % (std::int64_t{1} << low)) == 0);
    if (divisible) {
      std::int64_t q =
          (low == 0) ? in.delta : (in.delta / (std::int64_t{1} << low));
      if constexpr (Out == 1) {
        if ((q & 1) == 0)
          return MacroVal<1>::fromBits(Bits<1>{vMid != 0}, in.h);
        return MacroVal<1>::fromBits(Bits<1>{vMid != 0}, 1);
      } else if constexpr (Out < 64) {
        constexpr std::uint64_t mod = std::uint64_t{1} << Out;
        std::uint64_t rem = static_cast<std::uint64_t>(q) & (mod - 1);
        if (rem == 0)
          return MacroVal<Out>{vMid, 0, in.h};
        std::int64_t srem = (rem >= (mod >> 1))
                                ? -static_cast<std::int64_t>(mod - rem)
                                : static_cast<std::int64_t>(rem);
        return macroClampNoWrap<Out>(vMid, srem, in.h);
      } else {
        return in;
      }
    } else {
      std::uint64_t lowMask = (std::uint64_t{1} << low) - 1;
      std::uint64_t hNoCarry =
          macroNoWrapSteps(in.v0 & lowMask, lowMask, in.delta, in.h);
      return MacroVal<Out>::fromBits(Bits<Out>{vMid}, hNoCarry);
    }
  }
}

template <unsigned Total, unsigned Fw>
void macroAppendWideFieldMask(Bits<Total> &mask, std::uint64_t &steadyH,
                              bool &anyValid, unsigned &low,
                              const MacroVal<Fw> &f) noexcept {
  low -= Fw;
  if constexpr (Fw <= 64) {
    if (f.horizon() == 0) {
      anyValid = false;
      return;
    }
    if (f.slope() == 0 && f.horizon() > 1) {
      gfsim::detail::assignPackedSlice<Total, Fw>(
          low, [&](const auto &update) { update(mask, Bits<Fw>::ones()); });
      steadyH = std::min(steadyH, f.horizon());
    }
  } else {
    if (f.steadyH == 0) {
      anyValid = false;
      return;
    }
    if (f.steadyH > 1 && !(f.steadyMask == Bits<Fw>{})) {
      gfsim::detail::assignPackedSlice<Total, Fw>(
          low, [&](const auto &update) { update(mask, f.steadyMask); });
      steadyH = std::min(steadyH, f.steadyH);
    }
  }
}

template <unsigned... Widths>
auto macroConcat(const MacroVal<Widths> &...fields) noexcept {
  constexpr unsigned Total = (Widths + ...);
  if constexpr (Total == 1) {
    return std::get<0>(std::tie(fields...));
  } else if constexpr (Total <= 64) {
    std::uint64_t minH = std::min({fields.horizon()...});
    std::uint64_t v0 = 0;
    __int128 d128 = 0;
    unsigned low = Total;
    auto appendField = [&](const auto &f, unsigned w) {
      low -= w;
      std::uint64_t fv = f.bits0().value();
      v0 |= (fv << low);
      d128 += (static_cast<__int128>(f.slope()) << low);
    };
    (appendField(fields, Widths), ...);
    return macroClampNoWrap<Total>(v0, d128, minH);
  } else {
    auto packed = concatenate(fields.toKnownFourState()...).value();
    Bits<Total> mask{};
    std::uint64_t steadyH = kMacroInfHorizon;
    bool allValid = true;
    unsigned low = Total;
    (macroAppendWideFieldMask<Total, Widths>(mask, steadyH, allValid, low,
                                             fields),
     ...);
    if (!allValid)
      return MacroVal<Total>{packed, Bits<Total>{}, 0};
    if (mask == Bits<Total>{} || steadyH <= 1)
      return MacroVal<Total>{packed, Bits<Total>{}, 1};
    return MacroVal<Total>{packed, mask, steadyH};
  }
}

template <unsigned StateW, unsigned FieldW, unsigned Low>
MacroVal<StateW> macroReplaceSlice(const MacroVal<StateW> &base,
                                   const MacroVal<FieldW> &field) noexcept {
  if constexpr (Low == 0 && FieldW == StateW) {
    return field;
  } else if constexpr (Low == 0) {
    auto hi = macroSlice<StateW - FieldW, StateW>(base, FieldW);
    return macroConcat(hi, field);
  } else if constexpr (Low + FieldW == StateW) {
    auto lo = macroSlice<Low, StateW>(base, 0);
    return macroConcat(field, lo);
  } else {
    auto hi = macroSlice<StateW - (Low + FieldW), StateW>(base, Low + FieldW);
    auto lo = macroSlice<Low, StateW>(base, 0);
    return macroConcat(hi, field, lo);
  }
}

template <unsigned W>
MacroVal<W> macroSelect(const MacroVal<1> &cond, const MacroVal<W> &tVal,
                        const MacroVal<W> &fVal) noexcept {
  if constexpr (W == 1) {
    if (cond.v0) {
      std::uint64_t kz = std::max(std::min(cond.kOne, tVal.kZero),
                                  std::min(tVal.kZero, fVal.kZero));
      std::uint64_t ko = std::max(std::min(cond.kOne, tVal.kOne),
                                  std::min(tVal.kOne, fVal.kOne));
      return MacroVal<1>{tVal.v0, kz, ko};
    } else {
      std::uint64_t kz = std::max(std::min(cond.kZero, fVal.kZero),
                                  std::min(tVal.kZero, fVal.kZero));
      std::uint64_t ko = std::max(std::min(cond.kZero, fVal.kOne),
                                  std::min(tVal.kOne, fVal.kOne));
      return MacroVal<1>{fVal.v0, kz, ko};
    }
  } else if constexpr (W <= 64) {
    if (cond.v0) {
      std::uint64_t h = std::min(cond.kOne, tVal.h);
      if (tVal.v0 == fVal.v0 && tVal.delta == fVal.delta)
        h = std::max(h, std::min(tVal.h, fVal.h));
      return MacroVal<W>{tVal.v0, h > 1 ? tVal.delta : 0, h};
    } else {
      std::uint64_t h = std::min(cond.kZero, fVal.h);
      if (tVal.v0 == fVal.v0 && tVal.delta == fVal.delta)
        h = std::max(h, std::min(tVal.h, fVal.h));
      return MacroVal<W>{fVal.v0, h > 1 ? fVal.delta : 0, h};
    }
  } else {
    if (cond.v0) {
      if (cond.kOne == 0 || tVal.steadyH == 0)
        return MacroVal<W>::fromBits(tVal.v0, 0);
      std::uint64_t cap = std::min(cond.kOne, tVal.steadyH);
      if (cap <= 1 || tVal.steadyMask == Bits<W>{})
        return MacroVal<W>{tVal.v0, Bits<W>{}, 1};
      return MacroVal<W>{tVal.v0, tVal.steadyMask, cap};
    } else {
      if (cond.kZero == 0 || fVal.steadyH == 0)
        return MacroVal<W>::fromBits(fVal.v0, 0);
      std::uint64_t cap = std::min(cond.kZero, fVal.steadyH);
      if (cap <= 1 || fVal.steadyMask == Bits<W>{})
        return MacroVal<W>{fVal.v0, Bits<W>{}, 1};
      return MacroVal<W>{fVal.v0, fVal.steadyMask, cap};
    }
  }
}

inline MacroVal<1> macroLinearGeZero(__int128 d0, __int128 delta,
                                     std::uint64_t hab) noexcept {
  if (hab == 0)
    return MacroVal<1>{d0 >= 0, 0, 0};
  if (d0 >= 0) {
    if (delta >= 0)
      return MacroVal<1>{true, 0, hab};
    unsigned __int128 m = static_cast<unsigned __int128>(-delta);
    unsigned __int128 steps = 1 + static_cast<unsigned __int128>(d0) / m;
    std::uint64_t k1 = steps > kMacroInfHorizon
                           ? hab
                           : std::min(hab, static_cast<std::uint64_t>(steps));
    return MacroVal<1>{true, 0, k1};
  } else {
    if (delta <= 0)
      return MacroVal<1>{false, hab, 0};
    unsigned __int128 need = static_cast<unsigned __int128>(-d0);
    unsigned __int128 steps =
        1 + (need - 1) / static_cast<unsigned __int128>(delta);
    std::uint64_t k0 = steps > kMacroInfHorizon
                           ? hab
                           : std::min(hab, static_cast<std::uint64_t>(steps));
    return MacroVal<1>{false, k0, 0};
  }
}

template <unsigned W>
MacroVal<1> macroCmpEQ(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t hab = std::min(a.horizon(), b.horizon());
  if constexpr (W == 1) {
    return macroNot(macroXor(a, b));
  } else if constexpr (W <= 64) {
    __int128 d0 = static_cast<__int128>(a.v0) - static_cast<__int128>(b.v0);
    __int128 delta =
        static_cast<__int128>(a.delta) - static_cast<__int128>(b.delta);
    if (hab == 0)
      return MacroVal<1>{d0 == 0, 0, 0};
    if (d0 == 0)
      return MacroVal<1>{true, 0, delta == 0 ? hab : 1};
    if (delta == 0 || (d0 > 0 && delta >= 0) || (d0 < 0 && delta <= 0))
      return MacroVal<1>{false, hab, 0};
    unsigned __int128 dist =
        d0 > 0 ? static_cast<unsigned __int128>(d0)
               : static_cast<unsigned __int128>(-d0);
    unsigned __int128 step =
        delta > 0 ? static_cast<unsigned __int128>(delta)
                  : static_cast<unsigned __int128>(-delta);
    if ((dist % step) != 0)
      return MacroVal<1>{false, hab, 0};
    unsigned __int128 hit = dist / step;
    std::uint64_t k0 = hit > kMacroInfHorizon
                           ? hab
                           : std::min(hab, static_cast<std::uint64_t>(hit));
    return MacroVal<1>{false, k0, 0};
  } else {
    bool eq = (a.v0 == b.v0);
    return MacroVal<1>::fromBits(Bits<1>{eq}, hab);
  }
}

template <unsigned W>
MacroVal<1> macroCmpNE(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  return macroNot(macroCmpEQ(a, b));
}

template <unsigned W>
MacroVal<1> macroCmpUGE(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t hab = std::min(a.horizon(), b.horizon());
  if constexpr (W == 1) {
    return macroOr(a, macroNot(b));
  } else if constexpr (W <= 64) {
    __int128 d0 = static_cast<__int128>(a.v0) - static_cast<__int128>(b.v0);
    __int128 delta =
        static_cast<__int128>(a.delta) - static_cast<__int128>(b.delta);
    return macroLinearGeZero(d0, delta, hab);
  } else {
    bool r = gfsim::compare<gfsim::ComparePredicate::UGE>(
                 a.toKnownFourState(), b.toKnownFourState())
                 .value()
                 .toBool();
    return MacroVal<1>::fromBits(Bits<1>{r}, hab);
  }
}

template <unsigned W>
MacroVal<1> macroCmpULT(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  return macroNot(macroCmpUGE(a, b));
}

template <unsigned W>
MacroVal<1> macroCmpUGT(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  std::uint64_t hab = std::min(a.horizon(), b.horizon());
  if constexpr (W == 1) {
    return macroAnd(a, macroNot(b));
  } else if constexpr (W <= 64) {
    __int128 d0 = static_cast<__int128>(a.v0) - static_cast<__int128>(b.v0) - 1;
    __int128 delta =
        static_cast<__int128>(a.delta) - static_cast<__int128>(b.delta);
    return macroLinearGeZero(d0, delta, hab);
  } else {
    bool r = gfsim::compare<gfsim::ComparePredicate::UGT>(
                 a.toKnownFourState(), b.toKnownFourState())
                 .value()
                 .toBool();
    return MacroVal<1>::fromBits(Bits<1>{r}, hab);
  }
}

template <unsigned W>
MacroVal<1> macroCmpULE(const MacroVal<W> &a, const MacroVal<W> &b) noexcept {
  return macroNot(macroCmpUGT(a, b));
}

template <gfsim::ComparePredicate Pred, unsigned W>
MacroVal<1> macroCmpSigned(const MacroVal<W> &a,
                           const MacroVal<W> &b) noexcept {
  std::uint64_t hab = std::min(a.horizon(), b.horizon());
  if (a.slope() != 0 || b.slope() != 0)
    hab = std::min<std::uint64_t>(hab, 1);
  bool r = gfsim::compare<Pred>(a.toKnownFourState(), b.toKnownFourState())
               .value()
               .toBool();
  return MacroVal<1>::fromBits(Bits<1>{r}, hab);
}

} // namespace pyc_behavior
)cpp";

bool BehavioralEmitter::verifyStateMacroStepZ3(unsigned modIdx,
                                               unsigned stateIdx) {
  const auto &def = program.definitions[modIdx];
  if (!def.clocked)
    return false;
  const auto &plan = *def.clocked;
  auto varOp = plan.variables[stateIdx];
  Type varType = varOp.getInitial().getType();
  if (isa<ac::TableType>(varType))
    return false;
  auto widthOr = analysis.getPackedWidth(varType, {}, varOp);
  if (failed(widthOr) || *widthOr <= 1 || *widthOr > 64)
    return false;
  const unsigned targetW = static_cast<unsigned>(*widthOr);

  // Locate owning rule for stateIdx.
  const gfir::StructuredRule *owningRule = nullptr;
  for (const auto &r : plan.rules) {
    if (llvm::is_contained(r.writes, stateIdx)) {
      owningRule = &r;
      break;
    }
  }
  if (!owningRule)
    return false;

  auto ruleOp = owningRule->operation;
  Block &ruleBody = ruleOp.getBody().front();

  // Check if all operations in ruleBody are total QF_BV encodable ops (no loops
  // or methods; table writes to OTHER states are ignored in scalar state check).
  bool writesTargetNonConst = false;
  auto checkBlock = [&](auto &self, Block &blk) -> bool {
    for (Operation &op : blk) {
      if (isa<gfir::YieldOp, gfir::ReadOp, ac::StructCreateOp, ac::StructGetOp>(
              op))
        continue;
      if (auto wr = dyn_cast<gfir::WriteOp>(op)) {
        unsigned s = plan.stateAccesses.lookup(wr);
        if (s == stateIdx) {
          if (wr.getIndex())
            return false;
          if (!evaluateConstantValue(wr.getValue()).has_value())
            writesTargetNonConst = true;
        }
        continue;
      }
      if (auto br = dyn_cast<gfir::IfOp>(op)) {
        if (!self(self, br.getThenBody().front()) ||
            !self(self, br.getElseBody().front()))
          return false;
        continue;
      }
      if (!isTwoStateQfBvBitOp(&op))
        return false;
    }
    return true;
  };
  if (!checkBlock(checkBlock, ruleBody) || !writesTargetNonConst)
    return false;

  // Collect all scalar/struct states <= 64 bits accessed in this rule.
  llvm::SmallDenseSet<unsigned> ruleStates;
  ruleStates.insert(stateIdx);
  ruleBody.walk([&](Operation *op) {
    if (isa<gfir::ReadOp, gfir::WriteOp>(op)) {
      unsigned s = plan.stateAccesses.lookup(op);
      auto sVar = plan.variables[s];
      if (!isa<ac::TableType>(sVar.getInitial().getType())) {
        auto sw = analysis.getPackedWidth(sVar.getInitial().getType(), {}, sVar);
        if (succeeded(sw) && *sw >= 1 && *sw <= 64)
          ruleStates.insert(s);
      }
    }
  });

  std::string smtText;
  llvm::raw_string_ostream smt(smtText);
  smt << "(set-logic QF_BV)\n";

  // Declare initial states s0_k and state deltas ds_k.
  llvm::DenseMap<unsigned, unsigned> stateWidths;
  for (unsigned s : ruleStates) {
    auto sVar = plan.variables[s];
    unsigned w = static_cast<unsigned>(
        *analysis.getPackedWidth(sVar.getInitial().getType(), {}, sVar));
    stateWidths[s] = w;
    smt << "(declare-const s0_" << s << " (_ BitVec " << w << "))\n"
        << "(declare-const ds_" << s << " (_ BitVec " << w << "))\n";
    if (w == 1)
      smt << "(assert (= ds_" << s << " #b0))\n";
  }

  // Declare rule capture arguments cap0_j and capture deltas dcap_j.
  SmallVector<unsigned> capWidths;
  for (auto [idx, arg] : llvm::enumerate(ruleBody.getArguments())) {
    auto wOr = analysis.getPackedWidth(arg.getType(), {}, ruleOp);
    if (failed(wOr) || *wOr == 0 || *wOr > 4096)
      return false;
    unsigned w = static_cast<unsigned>(*wOr);
    capWidths.push_back(w);
    smt << "(declare-const cap0_" << idx << " (_ BitVec " << w << "))\n"
        << "(declare-const dcap_" << idx << " (_ BitVec " << w << "))\n";
    if (w == 1 || w > 64)
      smt << "(assert (= dcap_" << idx << " (_ bv0 " << w << ")))\n";
  }

  // Encode 4 consecutive rule evaluations (step = 0, 1, 2, 3) to discharge BOTH:
  //   1) Non-Vacuity Witness (horizon >= 4): there exists a 4-step trajectory
  //      with ds != 0 and invariant guards where step t produces s0 + (t+1)*ds
  //      (MUST be SAT; rejects vacuous bit-masked or LFSR states!).
  //   2) Universal Inductive Soundness: whenever steps 0 and 1 match s0 + ds
  //      and s0 + 2*ds with invariant guards, step 2 MUST match s0 + 3*ds
  //      (MUST be UNSAT!).
  SmallVector<SmallVector<std::string>, 4> stepPreds(4);
  llvm::DenseMap<unsigned, SmallVector<std::string, 4>> stepNextState;
  unsigned symCounter = 0;

  auto stepScalarTerm = [&](StringRef base, StringRef delta, unsigned w,
                            unsigned step) -> std::string {
    (void)w;
    std::string acc = base.str();
    for (unsigned i = 0; i < step; ++i)
      acc = "(bvadd " + acc + " " + delta.str() + ")";
    return acc;
  };

  for (unsigned step = 0; step < 4; ++step) {
    std::string pfx = "st" + std::to_string(step) + "_";
    llvm::DenseMap<unsigned, std::string> curStates;
    for (unsigned s : ruleStates) {
      unsigned w = stateWidths[s];
      curStates[s] = stepScalarTerm("s0_" + std::to_string(s),
                                    "ds_" + std::to_string(s), w, step);
    }
    llvm::DenseMap<Value, std::string> vals;
    for (auto [idx, arg] : llvm::enumerate(ruleBody.getArguments())) {
      vals[arg] = stepScalarTerm("cap0_" + std::to_string(idx),
                                 "dcap_" + std::to_string(idx), capWidths[idx],
                                 step);
    }

    auto encodeBlock = [&](auto &self, Block &blk,
                           const std::string &guardTerm,
                           llvm::DenseMap<unsigned, std::string> &stateEnv,
                           SmallVectorImpl<std::string> &yielded) -> bool {
      for (Operation &op : blk) {
        if (auto y = dyn_cast<gfir::YieldOp>(op)) {
          for (Value v : y.getValues())
            yielded.push_back(vals.lookup(v));
          return true;
        }
        if (auto rd = dyn_cast<gfir::ReadOp>(op)) {
          unsigned s = plan.stateAccesses.lookup(rd);
          if (!stateEnv.contains(s))
            return false;
          vals[rd.getValue()] = stateEnv[s];
          continue;
        }
        if (auto wr = dyn_cast<gfir::WriteOp>(op)) {
          unsigned s = plan.stateAccesses.lookup(wr);
          if (wr.getIndex() || !stateEnv.contains(s))
            continue;
          std::string rhs = vals.lookup(wr.getValue());
          if (rhs.empty())
            return false;
          unsigned sw = stateWidths[s];
          auto pathIt = plan.writePaths.find(wr);
          if (pathIt != plan.writePaths.end()) {
            unsigned low = pathIt->second.low;
            unsigned fw = pathIt->second.width;
            if (low != 0 || fw != sw) {
              std::string base = stateEnv[s];
              std::string merged = rhs;
              if (low > 0)
                merged = "(concat " + merged + " ((_ extract " +
                         std::to_string(low - 1) + " 0) " + base + "))";
              if (low + fw < sw)
                merged = "(concat ((_ extract " + std::to_string(sw - 1) + " " +
                         std::to_string(low + fw) + ") " + base + ") " +
                         merged + ")";
              rhs = std::move(merged);
            }
          }
          std::string upd = "(ite (= " + guardTerm + " #b1) " + rhs + " " +
                            stateEnv[s] + ")";
          std::string sym = pfx + "s_" + std::to_string(symCounter++);
          smt << "(define-fun " << sym << " () (_ BitVec " << sw << ") " << upd
              << ")\n";
          stateEnv[s] = std::move(sym);
          continue;
        }
        if (auto br = dyn_cast<gfir::IfOp>(op)) {
          std::string cond = vals.lookup(br.getPredicate());
          if (cond.empty())
            return false;
          // Record branch predicate invariance under active guard.
          stepPreds[step].push_back("(bvand " + guardTerm + " " + cond + ")");
          std::string gThen = "(bvand " + guardTerm + " " + cond + ")";
          std::string gElse =
              "(bvand " + guardTerm + " (bvnot " + cond + "))";
          auto thenStates = stateEnv;
          auto elseStates = stateEnv;
          SmallVector<std::string> yThen, yElse;
          if (!self(self, br.getThenBody().front(), gThen, thenStates, yThen) ||
              !self(self, br.getElseBody().front(), gElse, elseStates, yElse) ||
              yThen.size() != br.getNumResults() ||
              yElse.size() != br.getNumResults())
            return false;
          for (unsigned s : ruleStates) {
            if (thenStates[s] != elseStates[s]) {
              unsigned sw = stateWidths[s];
              std::string sym = pfx + "phi_s_" + std::to_string(symCounter++);
              smt << "(define-fun " << sym << " () (_ BitVec " << sw
                  << ") (ite (= " << cond << " #b1) " << thenStates[s] << " "
                  << elseStates[s] << "))\n";
              stateEnv[s] = std::move(sym);
            } else {
              stateEnv[s] = thenStates[s];
            }
          }
          for (auto [resIdx, resVal] : llvm::enumerate(br.getResults())) {
            auto rw = analysis.getPackedWidth(resVal.getType(), {}, br);
            if (failed(rw))
              return false;
            std::string sym = pfx + "phi_v_" + std::to_string(symCounter++);
            smt << "(define-fun " << sym << " () (_ BitVec " << *rw
                << ") (ite (= " << cond << " #b1) " << yThen[resIdx] << " "
                << yElse[resIdx] << "))\n";
            vals[resVal] = std::move(sym);
          }
          continue;
        }
        if (auto sel = dyn_cast<ac::BitsSelectOp>(op)) {
          std::string cond = vals.lookup(sel.getCondition());
          if (cond.empty())
            return false;
          stepPreds[step].push_back("(bvand " + guardTerm + " " + cond + ")");
        }
        auto rw = analysis.getPackedWidth(op.getResult(0).getType(), {}, &op);
        if (failed(rw))
          return false;
        SmallVector<std::string> args;
        for (Value operand : op.getOperands()) {
          std::string sub = vals.lookup(operand);
          if (sub.empty())
            return false;
          args.push_back(std::move(sub));
        }
        auto expr = smtStructOrBitOp(op, args);
        if (failed(expr))
          return false;
        std::string sym = pfx + "v_" + std::to_string(symCounter++);
        smt << "(define-fun " << sym << " () (_ BitVec " << *rw << ") "
            << *expr << ")\n";
        vals[op.getResult(0)] = std::move(sym);
      }
      return true;
    };

    SmallVector<std::string> dummyYield;
    if (!encodeBlock(encodeBlock, ruleBody, "#b1", curStates, dummyYield))
      return false;
    for (unsigned s : ruleStates)
      stepNextState[s].push_back(curStates[s]);
  }

  // Assert branch & select predicate invariance across steps 0, 1, 2.
  if (stepPreds[0].size() != stepPreds[1].size() ||
      stepPreds[0].size() != stepPreds[2].size() ||
      stepPreds[0].size() != stepPreds[3].size())
    return false;

  std::string s0 = "s0_" + std::to_string(stateIdx);
  std::string ds = "ds_" + std::to_string(stateIdx);
  const auto &n0 = stepNextState[stateIdx][0];
  const auto &n1 = stepNextState[stateIdx][1];
  const auto &n2 = stepNextState[stateIdx][2];
  const auto &n3 = stepNextState[stateIdx][3];

  // Express affine progression via exact (Z / 2^W Z, +) first-difference group
  // isomorphism (n0 - s0 == ds, n1 - n0 == ds, ...) paired with Z3 SOM
  // normalization + ITE cofactoring so s0 cancels algebraically before
  // bit-blasting (solving 32/41-bit DMA/pipeline proofs in ~20ms).
  std::string basePrefix = smt.str();
  {
    llvm::raw_string_ostream base(basePrefix);
    for (size_t i = 0; i < stepPreds[0].size(); ++i) {
      base << "(assert (= " << stepPreds[0][i] << " " << stepPreds[1][i]
           << "))\n"
           << "(assert (= " << stepPreds[1][i] << " " << stepPreds[2][i]
           << "))\n";
    }
    base << "(assert (distinct " << ds << " (_ bv0 " << targetW << ")))\n"
         << "(assert (= (bvsub " << n0 << " " << s0 << ") " << ds << "))\n"
         << "(assert (= (bvsub " << n1 << " " << n0 << ") " << ds << "))\n";
  }

  const std::string kMacroZ3CheckCmd =
      "(check-sat-using (or-else (try-for (then "
      "(using-params simplify :som true :pull_cheap_ite true) "
      "cofactor-term-ite (repeat (or-else split-clause skip)) "
      "(using-params simplify :som true) solve-eqs qfbv) 2500) qfbv))\n";

  // Non-incremental Query 1 (preserves Z3's full simplifier + mux cofactoring):
  // Non-vacuity 4-step witness check (MUST be SAT).
  std::string witScript = basePrefix;
  {
    llvm::raw_string_ostream wit(witScript);
    for (size_t i = 0; i < stepPreds[0].size(); ++i)
      wit << "(assert (= " << stepPreds[2][i] << " " << stepPreds[3][i]
          << "))\n";
    wit << "(assert (= (bvsub " << n2 << " " << n1 << ") " << ds << "))\n"
        << "(assert (= (bvsub " << n3 << " " << n2 << ") " << ds << "))\n"
        << kMacroZ3CheckCmd;
  }
  SmallVector<std::string> witAns;
  const bool witRan =
      runZ3Script(witScript, witAns, /*timeoutSeconds=*/5) &&
      witAns.size() == 1;
  const bool witnessSat = witRan && witAns[0] == "sat";

  bool soundUnsat = false;
  std::string statusLabel = "error";
  if (!witRan) {
    statusLabel = "error";
  } else if (!witnessSat) {
    statusLabel = (witAns[0] == "unsat") ? "sat_vacuous" : witAns[0];
  } else {
    // Non-incremental Query 2: Universal inductive soundness check (MUST be UNSAT).
    std::string sndScript = basePrefix;
    {
      llvm::raw_string_ostream snd(sndScript);
      snd << "(assert (distinct (bvsub " << n2 << " " << n1 << ") " << ds
          << "))\n"
          << kMacroZ3CheckCmd;
    }
    SmallVector<std::string> sndAns;
    const bool sndRan =
        runZ3Script(sndScript, sndAns, /*timeoutSeconds=*/5) &&
        sndAns.size() == 1;
    soundUnsat = sndRan && sndAns[0] == "unsat";
    statusLabel = sndRan ? sndAns[0] : "error";
  }

  const bool authorized = witnessSat && soundUnsat;
  auto modOp = def.module;
  llvm::raw_string_ostream cert(macroStepCertificates);
  cert << "// [PYC-FORMAL-MACROSTEP] module=" << modOp.getSymName()
       << " state=" << stateIdx << " width=" << targetW
       << " z3=" << statusLabel
       << " affine_authorized=" << (authorized ? 1 : 0) << "\n";
  return authorized;
}

void BehavioralEmitter::planMacroSteps() {
  const auto count = program.definitions.size();
  macroStepEligible.resize(count);
  macroAffineAuthorized.resize(count);
  for (unsigned idx = 0; idx < count; ++idx) {
    const auto &def = program.definitions[idx];
    if (def.clocked)
      macroAffineAuthorized[idx].resize(def.clocked->variables.size());
  }

  const char *disableEnv = std::getenv("PYC_DISABLE_MACROSTEP");
  if (disableEnv && StringRef(disableEnv) == "1")
    return;
  if (!singleEdgeRootEligible)
    return;

  for (unsigned idx = 0; idx < count; ++idx) {
    const auto &def = program.definitions[idx];
    if (def.hasChecks() || hasAssertions(def) || hasObservations(def) ||
        !def.inputAvailability.empty() || !def.outputAvailability.empty() ||
        !def.fieldOutputs.empty() || hasIncomingWrites(def) ||
        !def.childStates.empty() || nativeTables.contains(def.module) ||
        knownRecord(def) || wholeInput(def))
      continue;
    if (llvm::any_of(def.preparationInputs, [&](unsigned w) {
          return !isa<ac::BitsType>(def.wires[w].type);
        }))
      continue;
    if (llvm::any_of(def.outputs, [&](const auto &o) {
          return !isa<ac::BitsType>(def.wires[o.wire].type) ||
                 llvm::any_of(o.inputs, [&](unsigned iw) {
                   return !isa<ac::BitsType>(def.wires[iw].type);
                 });
        }))
      continue;
    if (!llvm::all_of(def.clockedCalls, [&](const auto &c) {
          return !c.domainInputs.has_value() &&
                 macroStepEligible.test(c.definition);
        }))
      continue;
    // Also check pure !isClocked callees referenced via wire.call.
    bool badWire = false;
    for (const auto &w : def.wires) {
      if (w.call && !macroStepEligible.test(w.call->definition)) {
        badWire = true;
        break;
      }
      if (auto *op = w.endpoint.value.getDefiningOp()) {
        if (isa<ac::TableMapOp, ac::TableViewOp, ac::TableSplatOp>(op)) {
          badWire = true;
          break;
        }
        if (auto get = dyn_cast<ac::TableGetOp>(op)) {
          auto tblIt = def.valueWires.find(get.getInput());
          auto idxIt = def.valueWires.find(get.getIndex());
          if (tblIt == def.valueWires.end() || tblIt->second.empty() ||
              !def.wires[tblIt->second.front()].state ||
              idxIt == def.valueWires.end() || idxIt->second.size() != 1 ||
              def.wires[idxIt->second.front()].width > 64) {
            badWire = true;
            break;
          }
        }
      }
    }
    if (badWire)
      continue;

    if (def.clocked) {
      const auto &plan = *def.clocked;
      auto hasSingleScalarWire = [&](Value v, unsigned maxW) -> bool {
        auto it = def.valueWires.find(v);
        if (it == def.valueWires.end() || it->second.size() != 1)
          return false;
        const auto &lw = def.wires[it->second.front()];
        return isa<ac::BitsType>(lw.type) && lw.width >= 1 && lw.width <= maxW;
      };
      bool badMemory = false;
      for (const auto &mem : plan.memories) {
        if (mem.transactional || !mem.raw || mem.addressWidth > 64) {
          badMemory = true;
          break;
        }
        auto rawIns = gfir::CallOp(mem.raw).getInputs();
        if (!hasSingleScalarWire(rawIns[mem.writeOffset()], 1)) {
          badMemory = true;
          break;
        }
        if (mem.asynchronous()) {
          if (!hasSingleScalarWire(rawIns[0], 64)) {
            badMemory = true;
            break;
          }
        } else {
          for (unsigned p = 0; p < mem.readPorts(); ++p) {
            if (!hasSingleScalarWire(rawIns[2 * p], 1) ||
                !hasSingleScalarWire(rawIns[2 * p + 1], 64)) {
              badMemory = true;
              break;
            }
          }
        }
      }
      if (badMemory)
        continue;
      if (llvm::any_of(plan.variables, [&](gfir::VarOp v) {
            return recordLayouts.contains(v);
          }))
        continue;
      if (llvm::any_of(plan.fifos, [&](const auto &f) {
            return !f.producers.empty() || !f.consumers.empty();
          }))
        continue;
      llvm::BitVector seenRuleWrites(plan.variables.size());
      bool badRule = false;
      for (const auto &rule : plan.rules) {
        if (rule.sampled || !rule.checks.empty() ||
            !rule.requirements.empty() || !rule.guardCaptures.empty() ||
            !rule.assertions.empty() || !rule.observations.empty() ||
            rule.afterSnapshot) {
          badRule = true;
          break;
        }
        for (unsigned s : rule.writes) {
          if (seenRuleWrites.test(s)) {
            badRule = true;
            break;
          }
          seenRuleWrites.set(s);
        }
        if (badRule)
          break;
        auto rOp = rule.operation;
        auto walkRes = rOp.getBody().front().walk([&](Operation *op) {
          if (isa<gfir::LoopOp, gfir::MethodOp, gfir::CallOp>(op))
            return WalkResult::interrupt();
          if (auto wr = dyn_cast<gfir::WriteOp>(op)) {
            unsigned s = plan.stateAccesses.lookup(wr);
            auto sVar = plan.variables[s];
            bool isTbl = isa<ac::TableType>(sVar.getInitial().getType());
            if (isTbl != static_cast<bool>(wr.getIndex()))
              return WalkResult::interrupt();
          }
          if (auto rd = dyn_cast<gfir::ReadOp>(op)) {
            unsigned s = plan.stateAccesses.lookup(rd);
            auto sVar = plan.variables[s];
            if (isa<ac::TableType>(sVar.getInitial().getType()))
              return WalkResult::interrupt();
          }
          return WalkResult::advance();
        });
        if (walkRes.wasInterrupted()) {
          badRule = true;
          break;
        }
      }
      if (badRule)
        continue;

      for (unsigned s = 0; s < plan.variables.size(); ++s)
        if (verifyStateMacroStepZ3(idx, s))
          macroAffineAuthorized[idx].set(s);
    }

    macroStepEligible.set(idx);
  }

  // Top-down demand-driven liveness pruning for macro-stepping:
  // Root MaxMacroStep()/ApplyMacroStep() never read root MacroResult outputs
  // (SimSystem::StepUpTo executes a real boundary Step() to sample outputs),
  // so dead-wire pruning eliminates ~90% of unobserved debug or trace status
  // output cones from pyc_eval_macrostep and pyc_apply_macrostep.
  macroNeededOutputs.resize(count);
  macroEvalWires.resize(count);
  macroApplyWires.resize(count);
  macroAllInputs.resize(count);
  for (unsigned idx = 0; idx < count; ++idx) {
    const auto &def = program.definitions[idx];
    macroNeededOutputs[idx].resize(def.outputs.size());
    macroEvalWires[idx].resize(def.order.size());
    macroApplyWires[idx].resize(def.order.size());
  }

  auto collectBaseSeeds = [&](unsigned idx, SmallVectorImpl<unsigned> &applySeeds,
                              SmallVectorImpl<unsigned> &evalSeeds) {
    const auto &def = program.definitions[idx];
    if (def.clocked) {
      for (unsigned rIdx = 0; rIdx < def.clocked->rules.size(); ++rIdx) {
        applySeeds.push_back(def.wires.size() + rIdx);
        auto rOp = def.clocked->rules[rIdx].operation;
        for (Value cap : rOp.getCaptures())
          for (unsigned lw : def.valueWires.find(cap)->second)
            applySeeds.push_back(lw);
      }
    }
    for (unsigned cIdx = 0; cIdx < def.clockedCalls.size(); ++cIdx) {
      applySeeds.push_back(def.firstClockedCallNode() + cIdx);
      const auto &call = def.clockedCalls[cIdx];
      auto cOp = call.operation;
      const auto &child = program.definitions[call.definition];
      ArrayRef<unsigned> childIns = macroAllInputs[call.definition].empty()
                                        ? ArrayRef<unsigned>(child.preparationInputs)
                                        : ArrayRef<unsigned>(macroAllInputs[call.definition]);
      for (unsigned cIn : childIns) {
        const auto &ep = child.wires[cIn].endpoint;
        unsigned argNo = cast<BlockArgument>(ep.value).getArgNumber();
        Value actual = cOp.getInputs()[argNo];
        const auto &leaves = def.valueWires.find(actual)->second;
        auto leaf = llvm::find_if(leaves, [&](unsigned lw) {
          return def.wires[lw].endpoint.path == ep.path;
        });
        if (leaf != leaves.end())
          applySeeds.push_back(*leaf);
      }
    }
    evalSeeds.assign(applySeeds.begin(), applySeeds.end());
    if (def.clocked) {
      for (const auto &fifo : def.clocked->fifos)
        if (auto raw = fifo.rawInput)
          evalSeeds.push_back(
              def.valueWires.find(raw.getInputs()[0])->second.front());
      for (const auto &mem : def.clocked->memories) {
        auto rawIns = gfir::CallOp(mem.raw).getInputs();
        evalSeeds.push_back(
            def.valueWires.find(rawIns[mem.writeOffset()])->second.front());
        if (mem.asynchronous()) {
          evalSeeds.push_back(def.valueWires.find(rawIns[0])->second.front());
        } else {
          for (unsigned p = 0; p < mem.readPorts(); ++p) {
            evalSeeds.push_back(
                def.valueWires.find(rawIns[2 * p])->second.front());
            evalSeeds.push_back(
                def.valueWires.find(rawIns[2 * p + 1])->second.front());
          }
        }
      }
    }
    for (unsigned resIdx : macroNeededOutputs[idx].set_bits())
      evalSeeds.push_back(def.outputs[resIdx].wire);
  };

  for (int idx = static_cast<int>(count) - 1; idx >= 0; --idx) {
    if (!macroStepEligible.test(idx))
      continue;
    const auto &def = program.definitions[idx];
    if (!isClocked(def)) {
      for (unsigned resIdx : macroNeededOutputs[idx].set_bits()) {
        auto cl = wireClosure(def, {def.outputs[resIdx].wire});
        for (unsigned wIdx : cl.set_bits())
          if (wIdx < def.wires.size() && def.wires[wIdx].call)
            macroNeededOutputs[def.wires[wIdx].call->definition].set(
                def.wires[wIdx].call->output);
      }
      continue;
    }
    llvm::BitVector inBits(def.wires.size());
    for (unsigned w : def.preparationInputs)
      inBits.set(w);
    for (unsigned resIdx : macroNeededOutputs[idx].set_bits())
      for (unsigned w : def.outputs[resIdx].inputs)
        inBits.set(w);
    for (unsigned w : inBits.set_bits())
      macroAllInputs[idx].push_back(w);

    SmallVector<unsigned> applySeeds, evalSeeds;
    collectBaseSeeds(idx, applySeeds, evalSeeds);
    auto prelimEval = wireClosure(def, evalSeeds);
    for (unsigned wIdx : prelimEval.set_bits()) {
      if (wIdx < def.wires.size() && def.wires[wIdx].call) {
        macroNeededOutputs[def.wires[wIdx].call->definition].set(
            def.wires[wIdx].call->output);
      }
    }
  }

  // Finalize exact apply/eval closures now that all children's macroAllInputs
  // are known, and mark only live child outputs in usedOutputs.
  for (unsigned idx = 0; idx < count; ++idx) {
    if (!macroStepEligible.test(idx) || !isClocked(program.definitions[idx]))
      continue;
    const auto &def = program.definitions[idx];
    SmallVector<unsigned> applySeeds, evalSeeds;
    collectBaseSeeds(idx, applySeeds, evalSeeds);
    macroApplyWires[idx] = wireClosure(def, applySeeds);
    macroEvalWires[idx] = wireClosure(def, evalSeeds);

    for (const auto &call : def.clockedCalls) {
      const auto &child = program.definitions[call.definition];
      for (unsigned resIdx : macroNeededOutputs[call.definition].set_bits())
        if (!child.outputs[resIdx].requiresPreparation &&
            child.outputs[resIdx].inputs.empty())
          usedOutputs[call.definition].set(resIdx);
    }
    for (unsigned wIdx : macroApplyWires[idx].set_bits()) {
      if (wIdx >= def.wires.size() || !def.wires[wIdx].call)
        continue;
      const auto &w = def.wires[wIdx];
      const auto &callee = program.definitions[w.call->definition];
      if (isClocked(callee) &&
          !callee.outputs[w.call->output].requiresPreparation)
        usedOutputs[w.call->definition].set(w.call->output);
    }
  }
}

FailureOr<std::string>
BehavioralEmitter::macroBitExpression(Operation *op, unsigned bitWidth,
                                      ArrayRef<std::string> args) {
  auto makeConstBits = [&](const llvm::APInt &val) -> std::string {
    if (bitWidth == 1)
      return "pyc_behavior::MacroVal<1>::constant(" +
             std::string(val.isOne() ? "true" : "false") + ")";
    if (bitWidth <= 64)
      return "pyc_behavior::MacroVal<" + std::to_string(bitWidth) +
             ">::constant(" + std::to_string(val.getZExtValue()) + "ULL)";
    return "pyc_behavior::MacroVal<" + std::to_string(bitWidth) +
           ">::fromBits(" + bitWords(val) + ")";
  };

  if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op)) {
    StringRef pat = c4.getPattern();
    if (pat.contains('x') || pat.contains('z'))
      return "pyc_behavior::MacroVal<" + std::to_string(bitWidth) + ">{}";
    return makeConstBits(llvm::APInt(bitWidth, pat, 2));
  }
  if (auto c = dyn_cast<ac::BitsConstantOp>(op)) {
    auto num = integer(c.getValue(), analysis, op);
    if (failed(num))
      return failure();
    return makeConstBits(num->zextOrTrunc(bitWidth));
  }
  if (auto un = dyn_cast<ac::BitsUnaryOp>(op)) {
    if (un.getOpcode() == "not")
      return "pyc_behavior::macroBitNot(" + args.front() + ")";
    return failure();
  }
  if (auto bin = dyn_cast<ac::BitsBinaryOp>(op)) {
    StringRef code = bin.getOpcode();
    if (code == "and")
      return "pyc_behavior::macroBitAnd(" + args[0] + ", " + args[1] + ")";
    if (code == "or")
      return "pyc_behavior::macroBitOr(" + args[0] + ", " + args[1] + ")";
    if (code == "xor")
      return "pyc_behavior::macroBitXor(" + args[0] + ", " + args[1] + ")";
    if (code == "add")
      return "pyc_behavior::macroAdd(" + args[0] + ", " + args[1] + ")";
    if (code == "sub")
      return "pyc_behavior::macroSub(" + args[0] + ", " + args[1] + ")";
    if (code == "mul")
      return "pyc_behavior::macroMul(" + args[0] + ", " + args[1] + ")";
    if (code == "shl")
      return "pyc_behavior::macroShl(" + args[0] + ", " + args[1] + ")";
    if (code == "lshr")
      return "pyc_behavior::macroLshr(" + args[0] + ", " + args[1] + ")";
    if (code == "ashr")
      return "pyc_behavior::macroAshr(" + args[0] + ", " + args[1] + ")";
    if (code == "udiv")
      return "pyc_behavior::macroUdiv(" + args[0] + ", " + args[1] + ")";
    if (code == "urem")
      return "pyc_behavior::macroUrem(" + args[0] + ", " + args[1] + ")";
    if (code == "sdiv")
      return "pyc_behavior::macroSdiv(" + args[0] + ", " + args[1] + ")";
    if (code == "srem")
      return "pyc_behavior::macroSrem(" + args[0] + ", " + args[1] + ")";
    return failure();
  }
  if (auto cmp = dyn_cast<ac::BitsCompareOp>(op)) {
    StringRef p = cmp.getPredicate();
    if (p == "eq" || p == "case_eq")
      return "pyc_behavior::macroCmpEQ(" + args[0] + ", " + args[1] + ")";
    if (p == "ne")
      return "pyc_behavior::macroCmpNE(" + args[0] + ", " + args[1] + ")";
    if (p == "ult")
      return "pyc_behavior::macroCmpULT(" + args[0] + ", " + args[1] + ")";
    if (p == "ule")
      return "pyc_behavior::macroCmpULE(" + args[0] + ", " + args[1] + ")";
    if (p == "ugt")
      return "pyc_behavior::macroCmpUGT(" + args[0] + ", " + args[1] + ")";
    if (p == "uge")
      return "pyc_behavior::macroCmpUGE(" + args[0] + ", " + args[1] + ")";
    if (p == "slt")
      return "pyc_behavior::macroCmpSigned<gfsim::ComparePredicate::SLT>(" +
             args[0] + ", " + args[1] + ")";
    if (p == "sle")
      return "pyc_behavior::macroCmpSigned<gfsim::ComparePredicate::SLE>(" +
             args[0] + ", " + args[1] + ")";
    if (p == "sgt")
      return "pyc_behavior::macroCmpSigned<gfsim::ComparePredicate::SGT>(" +
             args[0] + ", " + args[1] + ")";
    if (p == "sge")
      return "pyc_behavior::macroCmpSigned<gfsim::ComparePredicate::SGE>(" +
             args[0] + ", " + args[1] + ")";
    return failure();
  }
  if (isa<ac::BitsSelectOp>(op))
    return "pyc_behavior::macroSelect(" + args[0] + ", " + args[1] + ", " +
           args[2] + ")";
  if (isa<ac::BitsConcatOp>(op))
    return "pyc_behavior::macroConcat(" + join(args, ", ") + ")";
  if (auto sl = dyn_cast<ac::BitsExtractOp>(op)) {
    auto low = integer(sl.getLow(), analysis, op);
    if (failed(low))
      return failure();
    return "pyc_behavior::macroSlice<" + std::to_string(bitWidth) + ">(" +
           args.front() + ", " + std::to_string(low->getZExtValue()) + ")";
  }
  if (auto rz = dyn_cast<ac::BitsResizeOp>(op)) {
    if (rz.getMode() == "trunc")
      return "pyc_behavior::macroSlice<" + std::to_string(bitWidth) + ">(" +
             args.front() + ", 0)";
    if (rz.getMode() == "zext")
      return "pyc_behavior::macroZeroExtend<" + std::to_string(bitWidth) +
             ">(" + args.front() + ")";
    if (rz.getMode() == "sext")
      return "pyc_behavior::macroSignExtend<" + std::to_string(bitWidth) +
             ">(" + args.front() + ")";
    return failure();
  }
  return failure();
}

void BehavioralEmitter::declareMacroStepMembers(raw_ostream &out,
                                                unsigned index) {
  if (!macroStepEligible.test(index))
    return;
  const auto &def = program.definitions[index];
  if (!isClocked(def)) {
    for (unsigned resIdx : macroNeededOutputs[index].set_bits()) {
      const auto &output = def.outputs[resIdx];
      out << "  pyc_behavior::MacroVal<" << def.wires[output.wire].width
          << "> pyc_eval_macrostep_pure_" << resIdx << "(";
      llvm::interleaveComma(output.inputs, out, [&](unsigned inW) {
        out << "const pyc_behavior::MacroVal<" << def.wires[inW].width
            << "> &mv_" << inW;
      });
      out << ") const noexcept;\n";
    }
    return;
  }
  out << "  struct MacroInputs {\n";
  for (unsigned inW : macroAllInputs[index])
    out << "    pyc_behavior::MacroVal<" << def.wires[inW].width << "> in_"
        << inW << "{};\n";
  out << "    bool operator==(const MacroInputs &) const noexcept = default;\n"
      << "  };\n"
      << "  struct MacroResult {\n"
      << "    std::uint64_t horizon = 1;\n";
  for (unsigned resIdx : macroNeededOutputs[index].set_bits()) {
    unsigned ow = def.wires[def.outputs[resIdx].wire].width;
    out << "    pyc_behavior::MacroVal<" << ow << "> out_" << resIdx
        << " = pyc_behavior::MacroVal<" << ow << ">::fromBits(gfsim::Bits<"
        << ow << ">{}, pyc_behavior::kMacroInfHorizon);\n";
  }
  out << "    bool sameOutputs(const MacroResult &o) const noexcept {\n"
      << "      return true";
  for (unsigned resIdx : macroNeededOutputs[index].set_bits())
    out << " && out_" << resIdx << " == o.out_" << resIdx;
  out << ";\n    }\n"
      << "  };\n"
      << "  MacroResult pyc_eval_macrostep(const MacroInputs &pyc_in) const noexcept;\n"
      << "  bool pyc_stage_macrostep(std::uint64_t pyc_dt, const MacroInputs &pyc_in) noexcept;\n"
      << "  void pyc_commit_macrostep() noexcept;\n";
  if (def.clocked) {
    for (unsigned s = 0; s < def.clocked->variables.size(); ++s) {
      if (macroAffineAuthorized[index].test(s)) {
        out << "  std::uint64_t pyc_staged_s_" << s << " = 0;\n"
            << "  bool pyc_has_staged_s_" << s << " = false;\n";
      }
    }
  }
}

LogicalResult BehavioralEmitter::emitMacroStepMethods(raw_ostream &out,
                                                      unsigned index) {
  if (!macroStepEligible.test(index))
    return success();
  const auto &def = program.definitions[index];
  const auto name = moduleName(index);

  // Pure unclocked combinational module helper methods.
  if (!isClocked(def)) {
    for (unsigned resIdx : macroNeededOutputs[index].set_bits()) {
      const auto &output = def.outputs[resIdx];
      out << "pyc_behavior::MacroVal<" << def.wires[output.wire].width << "> "
          << name << "::pyc_eval_macrostep_pure_" << resIdx << "(";
      llvm::interleaveComma(output.inputs, out, [&](unsigned inW) {
        out << "const pyc_behavior::MacroVal<" << def.wires[inW].width
            << "> &mv_" << inW;
      });
      out << ") const noexcept {\n";
      const auto closure = wireClosure(def, {output.wire});
      for (unsigned node : def.order) {
        if (node >= def.wires.size() || !closure.test(node))
          continue;
        const auto &w = def.wires[node];
        if (isa<BlockArgument>(w.endpoint.value))
          continue;
        if (w.call) {
          auto member = instanceName(w.call->receiver);
          if (failed(member))
            return failure();
          SmallVector<std::string> args;
          for (unsigned d : w.dependencies)
            args.push_back("mv_" + std::to_string(d));
          out << "  const auto mv_" << node << " = " << *member
              << ".pyc_eval_macrostep_pure_" << w.call->output << "("
              << join(args, ", ") << ");\n";
          continue;
        }
        auto *op = w.endpoint.value.getDefiningOp();
        if (isa<ac::StructCreateOp, ac::StructGetOp>(op)) {
          out << "  const auto mv_" << node << " = mv_"
              << w.dependencies.front() << ";\n";
          continue;
        }
        SmallVector<std::string> args;
        for (unsigned d : w.dependencies)
          args.push_back("mv_" + std::to_string(d));
        auto expr = macroBitExpression(op, w.width, args);
        if (failed(expr))
          return failure();
        out << "  const auto mv_" << node << " = " << *expr << ";\n";
      }
      out << "  return mv_" << output.wire << ";\n}\n";
    }
    return success();
  }

  // Map each clocked child receiver Operation* to its index in def.clockedCalls.
  llvm::DenseMap<Operation *, unsigned> receiverToCallIdx;
  for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls))
    receiverToCallIdx[call.receiver] = cIdx;

  // Map all input BlockArgument wires (including ones only used by pure Moore
  // output getters and not in def.preparationInputs -> default 0 if unused, or
  // note: outputs that depend on un-prepared BlockArguments are only evaluated
  // when their inputs are available; initialize any non-preparation BlockArg
  // wire to zero constant so evaluation is well-formed).
  llvm::SmallDenseSet<unsigned> macroInputSet(macroAllInputs[index].begin(),
                                              macroAllInputs[index].end());

  const unsigned numVars = def.clocked ? def.clocked->variables.size() : 0;
  const unsigned numFifos = def.clocked ? def.clocked->fifos.size() : 0;
  SmallVector<unsigned> varWidths(numVars, 0);
  SmallVector<bool> varIsTable(numVars, false);
  SmallVector<uint64_t> varTableSizes(numVars, 0);
  if (def.clocked) {
    for (unsigned s = 0; s < numVars; ++s) {
      auto vOp = def.clocked->variables[s];
      Type vTy = vOp.getInitial().getType();
      if (auto tblTy = dyn_cast<ac::TableType>(vTy)) {
        varIsTable[s] = true;
        auto tSz = analysis.getTableSize(tblTy, {}, vOp);
        if (failed(tSz))
          return failure();
        varTableSizes[s] = *tSz;
      } else {
        auto wOr = analysis.getPackedWidth(vTy, {}, vOp);
        if (failed(wOr))
          return failure();
        varWidths[s] = static_cast<unsigned>(*wOr);
      }
    }
  }

  // Helper lambda to emit evaluation of a RuleOp block on MacroVals.
  auto emitMacroRuleBody = [&](raw_ostream &bodyOut,
                               const gfir::StructuredRule &rule,
                               unsigned rIdx) -> LogicalResult {
    auto rOp = rule.operation;
    Block &rBlk = rOp.getBody().front();
    const auto &plan = *def.clocked;
    unsigned localId = 0;

    // Pack rule captures into rule argument MacroVals.
    llvm::DenseMap<Value, std::string> valNames;
    for (auto [argIdx, pair] :
         llvm::enumerate(llvm::zip_equal(rBlk.getArguments(), rOp.getCaptures()))) {
      auto [arg, cap] = pair;
      SmallVector<unsigned> sorted = sortedValueLeaves(def, cap);
      std::string argName =
          "rv_" + std::to_string(rIdx) + "_arg_" + std::to_string(argIdx);
      if (sorted.size() == 1) {
        bodyOut << "      const auto " << argName << " = mv_" << sorted.front()
                << ";\n";
      } else {
        SmallVector<std::string> parts;
        for (unsigned lw : sorted)
          parts.push_back("mv_" + std::to_string(lw));
        bodyOut << "      const auto " << argName
                << " = pyc_behavior::macroConcat(" << join(parts, ", ")
                << ");\n";
      }
      valNames[arg] = std::move(argName);
    }

    llvm::SmallVector<unsigned, 8> ruleScalarWrites;
    for (unsigned s : rule.writes)
      if (!varIsTable[s])
        ruleScalarWrites.push_back(s);
    auto ruleStateVar = [&](unsigned s) -> std::string {
      if (llvm::is_contained(ruleScalarWrites, s))
        return "rule_cand_" + std::to_string(rIdx) + "_" + std::to_string(s);
      return "state_mv_" + std::to_string(s);
    };
    for (unsigned s : ruleScalarWrites)
      bodyOut << "      auto rule_cand_" << rIdx << "_" << s << " = state_mv_"
              << s << ";\n";

    auto emitBlk = [&](auto &self, Block &blk, StringRef guardVar,
                       SmallVectorImpl<std::string> &yieldVars)
        -> LogicalResult {
      for (Operation &op : blk) {
        if (auto y = dyn_cast<gfir::YieldOp>(op)) {
          for (Value v : y.getValues())
            yieldVars.push_back(valNames.lookup(v));
          return success();
        }
        if (auto rd = dyn_cast<gfir::ReadOp>(op)) {
          unsigned s = plan.stateAccesses.lookup(rd);
          std::string nm =
              "rv_" + std::to_string(rIdx) + "_" + std::to_string(localId++);
          bodyOut << "      const auto " << nm << " = " << ruleStateVar(s)
                  << ";\n";
          valNames[rd.getValue()] = std::move(nm);
          continue;
        }
        if (auto wr = dyn_cast<gfir::WriteOp>(op)) {
          unsigned s = plan.stateAccesses.lookup(wr);
          if (wr.getIndex()) {
            bodyOut << "      table_written_" << s
                    << " = pyc_behavior::macroOr(table_written_" << s << ", "
                    << guardVar << ");\n";
            continue;
          }
          std::string targetVar = ruleStateVar(s);
          std::string rhs = valNames.lookup(wr.getValue());
          auto pathIt = plan.writePaths.find(wr);
          if (pathIt != plan.writePaths.end() &&
              (pathIt->second.low != 0 ||
               pathIt->second.width != varWidths[s])) {
            rhs = "pyc_behavior::macroReplaceSlice<" +
                  std::to_string(varWidths[s]) + ", " +
                  std::to_string(pathIt->second.width) + ", " +
                  std::to_string(pathIt->second.low) + ">(" + targetVar + ", " +
                  rhs + ")";
          }
          bodyOut << "      " << targetVar << " = pyc_behavior::macroSelect("
                  << guardVar << ", " << rhs << ", " << targetVar << ");\n";
          continue;
        }
        if (auto br = dyn_cast<gfir::IfOp>(op)) {
          std::string cond = valNames.lookup(br.getPredicate());
          unsigned bid = localId++;
          std::string gThen =
              "g_then_" + std::to_string(rIdx) + "_" + std::to_string(bid);
          std::string gElse =
              "g_else_" + std::to_string(rIdx) + "_" + std::to_string(bid);
          bodyOut << "      if (" << guardVar
                  << ".v0) pyc_rule_h = std::min(pyc_rule_h, " << cond
                  << ".horizon());\n"
                  << "      const auto " << gThen
                  << " = pyc_behavior::macroAnd(" << guardVar << ", " << cond
                  << ");\n"
                  << "      const auto " << gElse
                  << " = pyc_behavior::macroAnd(" << guardVar
                  << ", pyc_behavior::macroNot(" << cond << "));\n";
          for (unsigned s : ruleScalarWrites)
            bodyOut << "      const auto pre_if_" << rIdx << "_" << bid << "_"
                    << s << " = " << ruleStateVar(s) << ";\n";
          SmallVector<std::string> yThen, yElse;
          if (failed(self(self, br.getThenBody().front(), gThen, yThen)))
            return failure();
          for (unsigned s : ruleScalarWrites)
            bodyOut << "      const auto then_if_" << rIdx << "_" << bid << "_"
                    << s << " = " << ruleStateVar(s) << ";\n"
                    << "      " << ruleStateVar(s) << " = pre_if_" << rIdx
                    << "_" << bid << "_" << s << ";\n";
          if (failed(self(self, br.getElseBody().front(), gElse, yElse)))
            return failure();
          for (unsigned s : ruleScalarWrites)
            bodyOut << "      " << ruleStateVar(s)
                    << " = pyc_behavior::macroSelect(" << cond << ", then_if_"
                    << rIdx << "_" << bid << "_" << s << ", " << ruleStateVar(s)
                    << ");\n";
          for (auto [resIdx, resVal] : llvm::enumerate(br.getResults())) {
            std::string phi =
                "rv_" + std::to_string(rIdx) + "_" + std::to_string(localId++);
            bodyOut << "      const auto " << phi
                    << " = pyc_behavior::macroSelect(" << cond << ", "
                    << yThen[resIdx] << ", " << yElse[resIdx] << ");\n";
            valNames[resVal] = std::move(phi);
          }
          continue;
        }
        if (isa<ac::StructCreateOp>(op)) {
          SmallVector<std::string> subs;
          for (Value operand : op.getOperands())
            subs.push_back(valNames.lookup(operand));
          std::string nm =
              "rv_" + std::to_string(rIdx) + "_" + std::to_string(localId++);
          if (subs.size() == 1)
            bodyOut << "      const auto " << nm << " = " << subs.front()
                    << ";\n";
          else
            bodyOut << "      const auto " << nm
                    << " = pyc_behavior::macroConcat(" << join(subs, ", ")
                    << ");\n";
          valNames[op.getResult(0)] = std::move(nm);
          continue;
        }
        if (auto get = dyn_cast<ac::StructGetOp>(op)) {
          auto off = fieldOffset(get);
          auto fw = analysis.getPackedWidth(get.getType(), {}, get);
          if (failed(off) || failed(fw))
            return failure();
          std::string nm =
              "rv_" + std::to_string(rIdx) + "_" + std::to_string(localId++);
          bodyOut << "      const auto " << nm << " = pyc_behavior::macroSlice<"
                  << *fw << ">(" << valNames.lookup(get->getOperand(0)) << ", "
                  << *off << ");\n";
          valNames[get.getResult()] = std::move(nm);
          continue;
        }
        auto rw = analysis.getPackedWidth(op.getResult(0).getType(), {}, &op);
        if (failed(rw))
          return failure();
        SmallVector<std::string> args;
        for (Value operand : op.getOperands())
          args.push_back(valNames.lookup(operand));
        auto expr =
            macroBitExpression(&op, static_cast<unsigned>(*rw), args);
        if (failed(expr))
          return failure();
        std::string nm =
            "rv_" + std::to_string(rIdx) + "_" + std::to_string(localId++);
        bodyOut << "      const auto " << nm << " = " << *expr << ";\n";
        valNames[op.getResult(0)] = std::move(nm);
      }
      return success();
    };

    bodyOut << "      const auto pyc_root_guard_" << rIdx
            << " = pyc_behavior::MacroVal<1>::constant(true);\n";
    SmallVector<std::string> ruleYields;
    if (failed(emitBlk(emitBlk, rBlk, "pyc_root_guard_" + std::to_string(rIdx),
                       ruleYields)))
      return failure();
    for (unsigned s : ruleScalarWrites)
      bodyOut << "      cand_state_" << s << " = rule_cand_" << rIdx << "_" << s
              << ";\n";
    for (auto [yIdx, yVar] : llvm::enumerate(ruleYields))
      bodyOut << "      const auto rule_res_" << rIdx << "_" << yIdx << " = "
              << yVar << ";\n";
    return success();
  };

  // Helper lambda to emit one demand-pruned graph + rule evaluation pass inside
  // pyc_eval_macrostep (or pyc_apply_macrostep when applyMode == true).
  auto emitGraphPass = [&](raw_ostream &pOut, bool applyMode) -> LogicalResult {
    const auto &liveNodes =
        applyMode ? macroApplyWires[index] : macroEvalWires[index];
    for (unsigned node : def.order) {
      if (!liveNodes.test(node))
        continue;
      if (node < def.wires.size()) {
        const auto &w = def.wires[node];
        if (isa<BlockArgument>(w.endpoint.value)) {
          if (macroInputSet.contains(node))
            pOut << "      const auto &mv_" << node << " = pyc_in.in_" << node
                 << ";\n";
          else
            pOut << "      const auto mv_" << node
                 << " = pyc_behavior::MacroVal<" << w.width << ">::fromBits("
                 << bitWords(llvm::APInt::getZero(w.width)) << ");\n";
          continue;
        }
        if (w.state) {
          unsigned s = *w.state;
          if (varIsTable[s])
            continue;
          if (w.low == 0 && w.width == varWidths[s])
            pOut << "      const auto &mv_" << node << " = state_mv_" << s
                 << ";\n";
          else
            pOut << "      const auto mv_" << node
                 << " = pyc_behavior::macroSlice<" << w.width << ">(state_mv_"
                 << s << ", " << w.low << ");\n";
          continue;
        }
        if (w.fifoQuery) {
          auto q = w.fifoQuery->second;
          if (q == gfir::StructuredFifoQuery::Valid)
            pOut << "      const auto mv_" << node
                 << " = pyc_behavior::MacroVal<1>::constant(false);\n";
          else if (q == gfir::StructuredFifoQuery::Ready)
            pOut << "      const auto mv_" << node
                 << " = pyc_behavior::MacroVal<1>::constant(true);\n";
          else
            pOut << "      const auto mv_" << node
                 << " = pyc_behavior::MacroVal<" << w.width << ">::fromBits("
                 << bitWords(llvm::APInt::getZero(w.width)) << ");\n";
          continue;
        }
        if (w.memory) {
          unsigned m = *w.memory;
          const auto &mem = def.clocked->memories[m];
          auto member = instanceName(mem.instance);
          if (failed(member))
            return failure();
          pOut << "      auto mv_" << node << " = pyc_behavior::MacroVal<"
               << w.width << ">{};\n";
          if (mem.asynchronous()) {
            unsigned addrWire =
                def.valueWires.find(gfir::CallOp(mem.raw).getInputs()[0])->second.front();
            pOut << "      if (mv_" << addrWire << ".horizon() > 0) {\n"
                 << "        const auto raw_m = " << *member
                 << ".read(gfsim::wire<gfsim::Bits<" << mem.addressWidth
                 << ">>::known(mv_" << addrWire << ".bits0()));\n"
                 << "        const auto &mem_p = pyc_behavior::pack(raw_m);\n"
                 << "        if (mem_p.isFullyKnown()) {\n"
                 << "          const std::uint64_t mh = (mv_" << addrWire
                 << ".slope() == 0) ? std::min(mem_const_h_" << m << ", mv_"
                 << addrWire << ".horizon()) : 1ULL;\n"
                 << "          mv_" << node << " = pyc_behavior::MacroVal<"
                 << w.width << ">::fromBits(pyc_behavior::slice<" << w.width
                 << ">(mem_p, " << w.low << ").value(), mh);\n"
                 << "        }\n"
                 << "      }\n";
          } else {
            unsigned port = cast<OpResult>(w.endpoint.value).getResultNumber();
            pOut << "      if (sync_mem_port_h_" << m << "_" << port
                 << " > 0) {\n"
                 << "        const auto &mem_p = pyc_behavior::pack(" << *member
                 << ".result(" << port << "));\n"
                 << "        if (mem_p.isFullyKnown()) {\n"
                 << "          mv_" << node << " = pyc_behavior::MacroVal<"
                 << w.width << ">::fromBits(pyc_behavior::slice<" << w.width
                 << ">(mem_p, " << w.low << ").value(), sync_mem_port_h_" << m
                 << "_" << port << ");\n"
                 << "        }\n"
                 << "      }\n";
          }
          continue;
        }
        if (w.ruleResult) {
          auto [rIdx, resOrd] = *w.ruleResult;
          auto rOp = def.clocked->rules[rIdx].operation;
          auto fullW = analysis.getPackedWidth(
              rOp.getFunctionType().getResult(resOrd), {}, rOp);
          if (failed(fullW))
            return failure();
          if (*fullW == w.width && w.low == 0)
            pOut << "      const auto &mv_" << node << " = rule_res_" << rIdx
                 << "_" << resOrd << ";\n";
          else
            pOut << "      const auto mv_" << node
                 << " = pyc_behavior::macroSlice<" << w.width << ">(rule_res_"
                 << rIdx << "_" << resOrd << ", " << w.low << ");\n";
          continue;
        }
        if (w.call) {
          const auto &callee = program.definitions[w.call->definition];
          if (!isClocked(callee)) {
            auto member = instanceName(w.call->receiver);
            if (failed(member))
              return failure();
            SmallVector<std::string> args;
            for (unsigned d : w.dependencies)
              args.push_back("mv_" + std::to_string(d));
            pOut << "      const auto mv_" << node << " = " << *member
                 << ".pyc_eval_macrostep_pure_" << w.call->output << "("
                 << join(args, ", ") << ");\n";
          } else {
            unsigned cIdx = receiverToCallIdx.lookup(w.call->receiver);
            if (applyMode) {
              // In applyMode (t = 0), read exact pre-update child output getter
              // for Moore/combinational outputs, or child_res for prepared outputs.
              const auto &cOut = callee.outputs[w.call->output];
              if (!cOut.requiresPreparation) {
                auto member = instanceName(w.call->receiver);
                if (failed(member))
                  return failure();
                SmallVector<std::string> fargs;
                for (unsigned d : w.dependencies)
                  fargs.push_back("mv_" + std::to_string(d) +
                                  ".toKnownFourState()");
                pOut << "      const auto raw_c_" << node << " = " << *member
                     << "." << functionName(w.call->output) << "("
                     << join(fargs, ", ") << ");\n"
                     << "      if (!raw_c_" << node
                     << ".isFullyKnown()) return false;\n"
                     << "      const auto mv_" << node
                     << " = pyc_behavior::MacroVal<" << w.width
                     << ">::fromBits(raw_c_" << node << ".value());\n";
              } else {
                pOut << "      const auto &mv_" << node << " = pyc_cm_" << cIdx
                     << ".out_" << w.call->output << ";\n";
              }
            } else {
              pOut << "      const auto &mv_" << node << " = pyc_cm_" << cIdx
                   << ".out_" << w.call->output << ";\n";
            }
          }
          continue;
        }
        auto *op = w.endpoint.value.getDefiningOp();
        if (auto get = dyn_cast_or_null<ac::TableGetOp>(op)) {
          unsigned resOrd = cast<OpResult>(w.endpoint.value).getResultNumber();
          unsigned tblWire =
              def.valueWires.find(get.getInput())->second.front();
          unsigned s = *def.wires[tblWire].state;
          unsigned idxWire =
              def.valueWires.find(get.getIndex())->second.front();
          uint64_t tSz = varTableSizes[s];
          if (resOrd == 1) {
            pOut << "      const bool in_rng_" << node << " = (mv_" << idxWire
                 << ".bits0().value() < " << tSz << "ULL);\n"
                 << "      const std::uint64_t rng_h_" << node << " = (mv_"
                 << idxWire << ".slope() == 0) ? mv_" << idxWire
                 << ".horizon() : 1ULL;\n"
                 << "      const auto mv_" << node
                 << " = pyc_behavior::MacroVal<1>::fromBits(gfsim::Bits<1>{in_rng_"
                 << node << "}, rng_h_" << node << ");\n";
          } else {
            pOut << "      auto mv_" << node << " = pyc_behavior::MacroVal<"
                 << w.width << ">::fromBits("
                 << bitWords(llvm::APInt::getZero(w.width)) << ", 0);\n"
                 << "      {\n"
                 << "        const std::uint64_t idx_v = mv_" << idxWire
                 << ".bits0().value();\n"
                 << "        if ( idx_v < " << tSz << "ULL) {\n"
                 << "          const auto &row_p = pyc_behavior::pack("
                 << stateName(s) << ".value().element(idx_v));\n"
                 << "          if (!row_p.isFullyKnown()) return "
                 << (applyMode ? "false" : "MacroResult{1}") << ";\n"
                 << "          const std::uint64_t th = (mv_" << idxWire
                 << ".slope() == 0) ? std::min(table_const_h_" << s << ", mv_"
                 << idxWire << ".horizon()) : 1ULL;\n"
                 << "          mv_" << node << " = pyc_behavior::MacroVal<"
                 << w.width << ">::fromBits(pyc_behavior::slice<" << w.width
                 << ">(row_p, " << w.low << ").value(), th);\n"
                 << "        } else {\n"
                 << "          return "
                 << (applyMode ? "false" : "MacroResult{1}") << ";\n"
                 << "        }\n"
                 << "      }\n";
          }
          continue;
        }
        if (isa<ac::StructCreateOp, ac::StructGetOp>(op)) {
          pOut << "      const auto &mv_" << node << " = mv_"
               << w.dependencies.front() << ";\n";
          continue;
        }
        SmallVector<std::string> args;
        for (unsigned d : w.dependencies)
          args.push_back("mv_" + std::to_string(d));
        auto expr = macroBitExpression(op, w.width, args);
        if (failed(expr))
          return failure();
        pOut << "      const auto mv_" << node << " = " << *expr << ";\n";
        continue;
      }

      if (def.clocked && node < def.firstClockedCallNode()) {
        unsigned rIdx = node - def.wires.size();
        if (failed(emitMacroRuleBody(pOut, def.clocked->rules[rIdx], rIdx)))
          return failure();
        continue;
      }

      if (node >= def.firstClockedCallNode()) {
        unsigned cIdx = node - def.firstClockedCallNode();
        const auto &call = def.clockedCalls[cIdx];
        const auto &child = program.definitions[call.definition];
        auto member = instanceName(call.receiver);
        if (failed(member))
          return failure();
        auto callOp = call.operation;
        if (!applyMode)
          pOut << "      typename " << moduleName(call.definition)
               << "::MacroInputs pyc_cin_" << cIdx << "{};\n";
        for (unsigned cIn : macroAllInputs[call.definition]) {
          const auto &ep = child.wires[cIn].endpoint;
          unsigned argNo = cast<BlockArgument>(ep.value).getArgNumber();
          Value actual = callOp.getInputs()[argNo];
          const auto &leaves = def.valueWires.find(actual)->second;
          auto leaf = llvm::find_if(leaves, [&](unsigned lw) {
            return def.wires[lw].endpoint.path == ep.path;
          });
          if (leaf == leaves.end())
            return failure();
          pOut << "      pyc_cin_" << cIdx << ".in_" << cIn << " = mv_"
               << *leaf << ";\n";
        }
        if (applyMode) {
          bool hasPrepOut = false;
          for (unsigned rOrd : macroNeededOutputs[call.definition].set_bits())
            if (child.outputs[rOrd].requiresPreparation)
              hasPrepOut = true;
          if (hasPrepOut)
            pOut << "      pyc_cm_" << cIdx << " = " << *member
                 << ".pyc_eval_macrostep(pyc_cin_" << cIdx << ");\n";
        } else {
          pOut << "      if (!(pyc_cin_" << cIdx << " == pyc_prev_cin_" << cIdx
               << ") || !pyc_cm_valid_" << cIdx << ") {\n"
               << "        pyc_prev_cin_" << cIdx << " = pyc_cin_" << cIdx
               << ";\n"
               << "        const auto pyc_next_cm_" << cIdx << " = " << *member
               << ".pyc_eval_macrostep(pyc_cin_" << cIdx << ");\n"
               << "        if (!pyc_cm_" << cIdx
               << ".sameOutputs(pyc_next_cm_" << cIdx << "))\n"
               << "          pyc_iter_changed = true;\n"
               << "        pyc_cm_" << cIdx << " = pyc_next_cm_" << cIdx << ";\n"
               << "        pyc_cm_valid_" << cIdx << " = true;\n"
               << "      }\n"
               << "      pyc_child_h = std::min(pyc_child_h, pyc_cm_" << cIdx
               << ".horizon);\n";
        }
      }
    }
    return success();
  };

  // Emit pyc_eval_macrostep.
  out << name << "::MacroResult " << name
      << "::pyc_eval_macrostep(const MacroInputs &pyc_in) const noexcept {\n";

  // 1) Runtime preconditions: all local FIFOs must be initialized & empty, and
  // all scalar/struct states must be fully known (4-state safe fallback to 1).
  if (def.clocked) {
    for (const auto &fifo : def.clocked->fifos) {
      auto member = instanceName(fifo.instance);
      if (failed(member))
        return failure();
      out << "  if (!" << *member
          << ".isInitializedEmpty()) return MacroResult{1};\n";
    }
    for (unsigned s = 0; s < numVars; ++s) {
      if (varIsTable[s])
        continue;
      out << "  const auto &raw_s_" << s << " = pyc_behavior::pack("
          << stateName(s) << ".value());\n"
          << "  if (!raw_s_" << s
          << ".isFullyKnown()) return MacroResult{1};\n";
    }
  }

  // Child evaluation caches across fixed-point iterations.
  for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls)) {
    out << "  typename " << moduleName(call.definition)
        << "::MacroInputs pyc_prev_cin_" << cIdx << "{};\n"
        << "  typename " << moduleName(call.definition)
        << "::MacroResult pyc_cm_" << cIdx << "{};\n"
        << "  bool pyc_cm_valid_" << cIdx << " = false;\n";
    // Seed Moore outputs of child cIdx at t = 0 so iter 0 sees exact v0 values!
    const auto &child = program.definitions[call.definition];
    auto member = instanceName(call.receiver);
    if (failed(member))
      return failure();
    for (unsigned resIdx : macroNeededOutputs[call.definition].set_bits()) {
      const auto &cOut = child.outputs[resIdx];
      if (!cOut.requiresPreparation && cOut.inputs.empty()) {
        out << "  {\n"
            << "    const auto init_co = " << *member << "."
            << functionName(resIdx) << "();\n"
            << "    if (!init_co.isFullyKnown()) return MacroResult{1};\n"
            << "    pyc_cm_" << cIdx << ".out_" << resIdx
            << " = pyc_behavior::MacroVal<" << child.wires[cOut.wire].width
            << ">::fromBits(init_co.value(), pyc_behavior::kMacroInfHorizon);\n"
            << "  }\n";
      }
    }
  }

  // Candidate affine deltas for local authorized states (discovered in pass 0,
  // verified for value + slope equivariance in pass 1).
  bool hasAnyAuthorizedAffine =
      def.clocked && macroAffineAuthorized[index].any();
  const unsigned numMemories =
      def.clocked ? def.clocked->memories.size() : 0;
  for (unsigned s = 0; s < numVars; ++s) {
    if (varIsTable[s]) {
      out << "  std::uint64_t table_const_h_" << s
          << " = pyc_behavior::kMacroInfHorizon;\n";
    } else if (macroAffineAuthorized[index].test(s)) {
      out << "  std::int64_t delta_s_" << s << " = 0;\n"
          << "  bool tried_delta_s_" << s << " = false;\n";
    }
  }
  if (def.clocked) {
    for (unsigned m = 0; m < numMemories; ++m) {
      const auto &mem = def.clocked->memories[m];
      if (mem.asynchronous()) {
        out << "  std::uint64_t mem_const_h_" << m
            << " = pyc_behavior::kMacroInfHorizon;\n";
      } else {
        auto member = instanceName(mem.instance);
        if (failed(member))
          return failure();
        for (unsigned p = 0; p < mem.readPorts(); ++p)
          out << "  std::uint64_t sync_mem_port_h_" << m << "_" << p << " = "
              << *member << ".isPortLive(" << p
              << ") ? pyc_behavior::kMacroInfHorizon : 0ULL;\n";
      }
    }
  }

  const bool isPureCombLeaf =
      def.clocked && numVars == 0 && numFifos == 0 && numMemories == 0 &&
      def.clockedCalls.empty();
  const bool hasIterativeStorage =
      numMemories > 0 ||
      llvm::any_of(varIsTable, [](bool isTbl) { return isTbl; });
  const int numPasses = std::max<int>(
      (numVars > 0 && hasAnyAuthorizedAffine) ? 2 : 1,
      hasIterativeStorage ? 3 : 1);
  const int maxContainerIters =
      def.clockedCalls.empty()
          ? 1
          : std::min<int>(8, static_cast<int>(def.clockedCalls.size()) + 3);

  out << "  MacroResult pyc_res{};\n"
      << "  pyc_res.horizon = "
      << (isPureCombLeaf ? "pyc_behavior::kMacroInfHorizon" : "1") << ";\n"
      << "  std::uint64_t pyc_last_rule_h = "
      << (isPureCombLeaf ? "pyc_behavior::kMacroInfHorizon" : "1") << ";\n";

  out << "  bool pyc_converged = false;\n"
      << "  for (int pyc_outer = 0; pyc_outer < "
      << std::max(numPasses, maxContainerIters) << "; ++pyc_outer) {\n"
      << "    bool pyc_iter_changed = false;\n"
      << "    std::uint64_t pyc_rule_h = pyc_behavior::kMacroInfHorizon;\n"
      << "    std::uint64_t pyc_child_h = pyc_behavior::kMacroInfHorizon;\n";

  for (unsigned s = 0; s < numVars; ++s) {
    if (varIsTable[s]) {
      out << "    auto table_written_" << s
          << " = pyc_behavior::MacroVal<1>::constant(false);\n";
    } else {
      unsigned w = varWidths[s];
      if (macroAffineAuthorized[index].test(s)) {
        out << "    const auto state_mv_" << s
            << " = pyc_behavior::macroClampNoWrap<" << w << ">(raw_s_" << s
            << ".value().value(), delta_s_" << s
            << ", pyc_behavior::kMacroInfHorizon);\n";
      } else {
        out << "    const auto state_mv_" << s
            << " = pyc_behavior::MacroVal<" << w << ">::fromBits(raw_s_" << s
            << ".value(), pyc_behavior::kMacroInfHorizon);\n";
      }
      out << "    auto cand_state_" << s << " = state_mv_" << s << ";\n";
    }
  }

  out << "    {\n";
  if (failed(emitGraphPass(out, /*applyMode=*/false)))
    return failure();

  // Check FIFO push-free horizons (`rawInput` valid wire must be 0 at t = 0)
  // and StructuredMemory write-free / read-invariant horizons.
  if (def.clocked) {
    for (const auto &fifo : def.clocked->fifos) {
      if (auto raw = fifo.rawInput) {
        unsigned vWire = def.valueWires.find(raw.getInputs()[0])->second.front();
        out << "      if (mv_" << vWire
            << ".v0) pyc_rule_h = 1;\n"
            << "      else pyc_rule_h = std::min(pyc_rule_h, mv_" << vWire
            << ".kZero);\n";
      }
    }
    for (unsigned m = 0; m < numMemories; ++m) {
      const auto &mem = def.clocked->memories[m];
      auto rawIns = gfir::CallOp(mem.raw).getInputs();
      unsigned wvWire =
          def.valueWires.find(rawIns[mem.writeOffset()])->second.front();
      if (mem.asynchronous()) {
        out << "      if (mv_" << wvWire << ".v0) {\n"
            << "        pyc_rule_h = 1;\n"
            << "        if (mem_const_h_" << m << " != 1ULL) {\n"
            << "          mem_const_h_" << m << " = 1ULL;\n"
            << "          pyc_iter_changed = true;\n"
            << "        }\n"
            << "      } else {\n"
            << "        if (mem_const_h_" << m << " != mv_" << wvWire
            << ".kZero) {\n"
            << "          mem_const_h_" << m << " = mv_" << wvWire
            << ".kZero;\n"
            << "          pyc_iter_changed = true;\n"
            << "        }\n"
            << "        pyc_rule_h = std::min(pyc_rule_h, mv_" << wvWire
            << ".kZero);\n"
            << "      }\n";
      } else {
        auto member = instanceName(mem.instance);
        if (failed(member))
          return failure();
        out << "      if (mv_" << wvWire << ".v0) pyc_rule_h = 1;\n";
        for (unsigned p = 0; p < mem.readPorts(); ++p) {
          unsigned renWire =
              def.valueWires.find(rawIns[2 * p])->second.front();
          unsigned raddrWire =
              def.valueWires.find(rawIns[2 * p + 1])->second.front();
          out << "      {\n"
              << "        std::uint64_t next_ph = 0ULL;\n"
              << "        if (!" << *member << ".isPortLive(" << p << ")) {\n"
              << "          if (mv_" << wvWire << ".v0 || mv_" << renWire
              << ".v0) pyc_rule_h = 1;\n"
              << "          else pyc_rule_h = std::min({pyc_rule_h, mv_"
              << wvWire << ".kZero, mv_" << renWire << ".kZero});\n"
              << "        } else if (!mv_" << wvWire << ".v0 && mv_" << renWire
              << ".v0 && mv_" << raddrWire << ".horizon() > 0 && mv_"
              << raddrWire << ".slope() == 0 && " << *member
              << ".holdsSteadyRead(" << p << ", mv_" << raddrWire
              << ".bits0())) {\n"
              << "          next_ph = std::min({mv_" << wvWire << ".kZero, mv_"
              << renWire << ".kOne, mv_" << raddrWire << ".horizon()});\n"
              << "          pyc_rule_h = std::min(pyc_rule_h, next_ph);\n"
              << "        } else {\n"
              << "          next_ph = 1ULL;\n"
              << "          pyc_rule_h = 1;\n"
              << "        }\n"
              << "        if (sync_mem_port_h_" << m << "_" << p
              << " != next_ph) {\n"
              << "          sync_mem_port_h_" << m << "_" << p
              << " = next_ph;\n"
              << "          pyc_iter_changed = true;\n"
              << "        }\n"
              << "      }\n";
        }
      }
    }
  }

  // Update / verify local state transitions & table non-write horizons.
  for (unsigned s = 0; s < numVars; ++s) {
    if (varIsTable[s]) {
      out << "      if (table_written_" << s
          << ".v0) pyc_rule_h = 1;\n"
          << "      else {\n"
          << "        if (table_const_h_" << s << " != table_written_" << s
          << ".kZero) {\n"
          << "          table_const_h_" << s << " = table_written_" << s
          << ".kZero;\n"
          << "          pyc_iter_changed = true;\n"
          << "        }\n"
          << "        pyc_rule_h = std::min(pyc_rule_h, table_written_" << s
          << ".kZero);\n"
          << "      }\n";
    } else if (macroAffineAuthorized[index].test(s)) {
      unsigned w = varWidths[s];
      out << "      if (cand_state_" << s << ".horizon() == 0) {\n"
          << "        pyc_rule_h = 1;\n"
          << "      } else {\n"
          << "        const std::int64_t new_d = "
             "pyc_behavior::macroSignedModularDelta<"
          << w << ">(state_mv_" << s << ".v0, cand_state_" << s << ".v0);\n"
          << "        if (!tried_delta_s_" << s << " && new_d != delta_s_" << s
          << ") {\n"
          << "          tried_delta_s_" << s << " = true;\n"
          << "          delta_s_" << s << " = new_d;\n"
          << "          pyc_iter_changed = true;\n"
          << "        } else if (new_d != delta_s_" << s
          << " || (cand_state_" << s << ".horizon() > 1 && cand_state_" << s
          << ".delta != delta_s_" << s << ")) {\n"
          << "          pyc_rule_h = 1;\n"
          << "        } else {\n"
          << "          pyc_rule_h = std::min({pyc_rule_h, state_mv_" << s
          << ".horizon(), cand_state_" << s << ".horizon()});\n"
          << "        }\n"
          << "      }\n";
    } else {
      out << "      if (!(cand_state_" << s << ".bits0() == state_mv_" << s
          << ".bits0()) || cand_state_" << s << ".slope() != 0) {\n"
          << "        pyc_rule_h = 1;\n"
          << "      } else {\n"
          << "        pyc_rule_h = std::min(pyc_rule_h, cand_state_" << s
          << ".horizon());\n"
          << "      }\n";
    }
  }

  // Populate live outputs from this iteration.
  for (unsigned resIdx : macroNeededOutputs[index].set_bits())
    out << "      pyc_res.out_" << resIdx << " = mv_"
        << def.outputs[resIdx].wire << ";\n";
  if (!isPureCombLeaf) {
    out << "      pyc_last_rule_h = std::max<std::uint64_t>(1, pyc_rule_h);\n"
        << "      pyc_res.horizon = std::max<std::uint64_t>(1, "
           "std::min(pyc_rule_h, pyc_child_h));\n";
  }
  out << "    }\n"
      << "    if (!pyc_iter_changed) {\n"
      << "      pyc_converged = true;\n"
      << "      break;\n"
      << "    }\n"
      << "  }\n"
      << "  if (!pyc_converged) {\n"
      << "    pyc_res.horizon = 1;\n"
      << "    pyc_last_rule_h = 1;\n"
      << "  }\n";
  // Clamp each live output ONLY to the local rule/FIFO horizon (`pyc_last_rule_h`)
  // when that output's dependency closure actually reads local state/FIFO/rule
  // wires (avoiding spurious horizon feedback loops across independent sibling
  // child outputs such as combinational ready pass-throughs!).
  if (!isPureCombLeaf) {
    for (unsigned resIdx : macroNeededOutputs[index].set_bits()) {
      const auto &output = def.outputs[resIdx];
      const auto outCl = wireClosure(def, {output.wire});
      bool touchesOwnedState = false;
      for (unsigned n : outCl.set_bits()) {
        if (n >= def.wires.size() && n < def.firstClockedCallNode()) {
          touchesOwnedState = true;
          break;
        }
        if (n < def.wires.size() &&
            (def.wires[n].state || def.wires[n].fifoQuery ||
             def.wires[n].memory || def.wires[n].ruleResult)) {
          touchesOwnedState = true;
          break;
        }
      }
      unsigned ow = def.wires[output.wire].width;
      StringRef capExpr = touchesOwnedState
                              ? StringRef("pyc_last_rule_h")
                              : StringRef("(pyc_converged ? pyc_behavior::kMacroInfHorizon : std::uint64_t{1})");
      if (ow == 1) {
        out << "  if (pyc_res.out_" << resIdx << ".v0) pyc_res.out_" << resIdx
            << ".kOne = std::min(pyc_res.out_" << resIdx << ".kOne, " << capExpr
            << ");\n"
            << "  else pyc_res.out_" << resIdx
            << ".kZero = std::min(pyc_res.out_" << resIdx << ".kZero, "
            << capExpr << ");\n";
      } else {
        out << "  pyc_res.out_" << resIdx << ".clampHorizon(" << capExpr
            << ");\n";
      }
    }
  }
  out << "  return pyc_res;\n}\n";

  // Emit two-phase hierarchical macro-step staging and commit:
  //   1) pyc_stage_macrostep(pyc_dt, pyc_in): strictly read-only on all
  //      committed State<T>/memories across the whole module tree (no child
  //      commits prematurely before sibling/parent combinational getters run),
  //      recording next values in pyc_staged_s_<s>;
  //   2) pyc_commit_macrostep(): atomically commits all staged states and
  //      synchronizes clocks/quiescence across the hierarchy.
  out << "bool " << name
      << "::pyc_stage_macrostep(std::uint64_t pyc_dt, const MacroInputs &pyc_in) noexcept {\n"
      << "  if (pyc_dt == 0) return true;\n";
  for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls)) {
    const auto &child = program.definitions[call.definition];
    out << "  typename " << moduleName(call.definition)
        << "::MacroInputs pyc_cin_" << cIdx << "{};\n";
    bool hasPrepOut = false;
    for (unsigned rOrd : macroNeededOutputs[call.definition].set_bits())
      if (child.outputs[rOrd].requiresPreparation)
        hasPrepOut = true;
    if (hasPrepOut)
      out << "  typename " << moduleName(call.definition)
          << "::MacroResult pyc_cm_" << cIdx << "{};\n";
  }
  for (unsigned s = 0; s < numVars; ++s) {
    if (varIsTable[s]) {
      out << "  const std::uint64_t table_const_h_" << s
          << " = pyc_behavior::kMacroInfHorizon;\n"
          << "  auto table_written_" << s
          << " = pyc_behavior::MacroVal<1>::constant(false);\n";
    } else {
      unsigned w = varWidths[s];
      out << "  const auto &raw_s_" << s << " = pyc_behavior::pack("
          << stateName(s) << ".value());\n"
          << "  if (!raw_s_" << s << ".isFullyKnown()) return false;\n"
          << "  const auto state_mv_" << s << " = pyc_behavior::MacroVal<" << w
          << ">::fromBits(raw_s_" << s << ".value());\n"
          << "  auto cand_state_" << s << " = state_mv_" << s << ";\n";
    }
  }
  if (def.clocked) {
    for (unsigned m = 0; m < numMemories; ++m) {
      const auto &mem = def.clocked->memories[m];
      if (mem.asynchronous()) {
        out << "  const std::uint64_t mem_const_h_" << m
            << " = pyc_behavior::kMacroInfHorizon;\n"
            << "  (void)mem_const_h_" << m << ";\n";
      } else {
        auto member = instanceName(mem.instance);
        if (failed(member))
          return failure();
        for (unsigned p = 0; p < mem.readPorts(); ++p)
          out << "  const std::uint64_t sync_mem_port_h_" << m << "_" << p
              << " = " << *member << ".isPortLive(" << p
              << ") ? pyc_behavior::kMacroInfHorizon : 0ULL;\n"
              << "  (void)sync_mem_port_h_" << m << "_" << p << ";\n";
      }
    }
  }
  if (def.clocked && !def.clocked->rules.empty())
    out << "  std::uint64_t pyc_rule_h = pyc_behavior::kMacroInfHorizon;\n"
        << "  (void)pyc_rule_h;\n";
  out << "  {\n";
  if (failed(emitGraphPass(out, /*applyMode=*/true)))
    return failure();
  out << "  }\n";

  // Stage local authorized affine states from the t = 0 snapshot.
  for (unsigned s = 0; s < numVars; ++s) {
    if (varIsTable[s] || !macroAffineAuthorized[index].test(s))
      continue;
    unsigned w = varWidths[s];
    out << "  pyc_has_staged_s_" << s << " = false;\n"
        << "  {\n"
        << "    const std::uint64_t s0 = state_mv_" << s << ".v0;\n"
        << "    const std::uint64_t s1 = cand_state_" << s << ".v0;\n"
        << "    if (s1 != s0) {\n"
        << "      const std::uint64_t step_u = s1 - s0;\n"
        << "      pyc_staged_s_" << s << " = (s0 + pyc_dt * step_u) & "
           "pyc_behavior::MacroVal<"
        << w << ">::kMask;\n"
        << "      pyc_has_staged_s_" << s << " = true;\n"
        << "    }\n"
        << "  }\n";
  }

  // Stage all stateful clocked children while all committed states are still at t = 0.
  for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls)) {
    const auto &child = program.definitions[call.definition];
    const bool pureCombChild =
        child.clocked && child.clocked->variables.empty() &&
        child.clocked->fifos.empty() && child.clocked->memories.empty() &&
        child.clockedCalls.empty();
    if (pureCombChild)
      continue;
    auto member = instanceName(call.receiver);
    if (failed(member))
      return failure();
    out << "  if (!" << *member << ".pyc_stage_macrostep(pyc_dt, pyc_cin_"
        << cIdx << ")) return false;\n";
  }
  out << "  return true;\n}\n";

  out << "void " << name << "::pyc_commit_macrostep() noexcept {\n";
  for (unsigned s = 0; s < numVars; ++s) {
    if (varIsTable[s] || !macroAffineAuthorized[index].test(s))
      continue;
    unsigned w = varWidths[s];
    out << "  if (pyc_has_staged_s_" << s << ") {\n"
        << "    using WireT = std::remove_cvref_t<decltype(" << stateName(s)
        << ".value())>;\n"
        << "    " << stateName(s)
        << ".setDirect(pyc_behavior::unpack<WireT>(gfsim::FourState<" << w
        << ">::known(gfsim::Bits<" << w << ">{pyc_staged_s_" << s << "})));\n"
        << "    pyc_has_staged_s_" << s << " = false;\n"
        << "  }\n";
  }
  for (const auto &call : def.clockedCalls) {
    const auto &child = program.definitions[call.definition];
    const bool pureCombChild =
        child.clocked && child.clocked->variables.empty() &&
        child.clocked->fifos.empty() && child.clocked->memories.empty() &&
        child.clockedCalls.empty();
    if (pureCombChild)
      continue;
    auto member = instanceName(call.receiver);
    if (failed(member))
      return failure();
    out << "  " << *member << ".pyc_commit_macrostep();\n";
  }
  if (def.clocked) {
    for (const auto &mem : def.clocked->memories) {
      auto member = instanceName(mem.instance);
      if (failed(member))
        return failure();
      out << "  " << *member << ".syncClockHigh();\n";
    }
    if (needsDomain(*def.clocked))
      out << "  pyc_domain.syncClockHigh();\n";
  }
  if (statefulQuiescent.test(index) || combQuiescentPlans.contains(index))
    out << "  pyc_invalidate_quiescence();\n";
  if (stablePreparations.contains(def.module))
    out << "  pyc_pending_low = false;\n  pyc_reuse_prepared = false;\n";
  if (memoizedRules.test(index))
    out << "  pyc_memo_key.reset();\n";
  out << "}\n";
  return success();
}
