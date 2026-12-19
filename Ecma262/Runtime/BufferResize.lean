module

public import Ecma262.Runtime.BufferResize.Scenario

@[expose] public section

/-!
ArrayBuffer.prototype.resize. The installed method relation is
BufferResize.installed. Its paths are classified by success_iff and
abrupt_iff. Host handling, fallback, byte retention and a public
transfer during argument conversion are proved separately.
-/
