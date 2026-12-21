// Served only by preview.py. Preserve the reading position across builds.
(() => {
  const revision = document.currentScript.dataset.revision;
  const key = "diamond-preview-scroll";
  const previous = sessionStorage.getItem(key);
  if (previous !== null) {
    sessionStorage.removeItem(key);
    window.addEventListener("load", () => requestAnimationFrame(() => {
      window.scrollTo({ top: Number(previous), behavior: "instant" });
    }), { once: true });
  }
  const notice = document.createElement("div");
  notice.setAttribute("role", "status");
  notice.style.cssText = "position:fixed;bottom:1rem;left:1rem;right:1rem;z-index:100;background:#452923;color:white;padding:12px 16px;border-radius:5px";
  notice.hidden = true;
  document.body.append(notice);
  async function check() {
    try {
      const response = await fetch("/_status", {cache:"no-store"});
      if (!response.ok) throw new Error();
      const state = await response.json();
      notice.hidden = !state.error;
      if (state.error) {
        notice.textContent = "Draft saved. Preview paused. " + state.error;
      } else if (state.revision !== revision) {
        sessionStorage.setItem(key, String(window.scrollY));
        window.location.reload();
        return;
      }
    } catch {
      notice.textContent = "Preview disconnected. Waiting for the local server.";
      notice.hidden = false;
    }
    setTimeout(check, document.hidden ? 2500 : 650);
  }
  check();
})();
